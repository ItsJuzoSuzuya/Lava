use std::{collections::HashMap, mem::discriminant};

use crate::{declaration::{Declaration, DeclarationKind, Extern, ExternItem, TypeParam, Visibility}, diagnostic, expression::{Block, Expr, ExprKind, LambdaParam, ListRest, MatchArm, Pattern, prelude_variant_enum}, field::Field, lexer::{LexError, LexErrorKind, Lexer}, param::{Param, Refine, only_calls}, span::Span, statement::{Stmt, StmtKind}, token::Token, r#type::Type};

/// Errors that can occur while parsing a source file.
enum ParseError {
    ParamTypeMissing { span: Span, context: &'static str },
    ParamTypeNotAllowed { span: Span },
    UnexpectedEOF { span: Span, context: &'static str },
    UnexpectedToken { expected: Token, got: Token, span: Span, context: &'static str },
    ExpectedDeclaration { got: Token, span: Span, context: &'static str },
    /// An `if` without braces holding another `if` with an `else`, like
    /// `if a if b x(); else y();`: which `if` the `else` belongs to isn't clear.
    AmbiguousElse { span: Span },
    Lex(LexError),
}

impl ParseError {
    /// Stops compiling with the message for this error, see [`diagnostic::throw`].
    ///
    /// `source` is the parsed source code, used to print the offending line.
    fn throw(self, source: &str) -> ! {
        let (message, span) = match self {
            ParseError::ParamTypeMissing { span, context } =>
                (format!("parameter needs a clear type declaration {}", context), span),
            ParseError::ParamTypeNotAllowed { span } =>
                ("parameter name can only be an Identifier or self".to_string(), span),
            ParseError::UnexpectedEOF { span, context } =>
                (format!("unexpected end of file {}", context), span),
            // Tokens with a value are expected as any value of their kind
            ParseError::UnexpectedToken { expected: Token::Identifier(_), got, span, context } =>
                (format!("expected a name {}, got '{}'", context, got), span),
            ParseError::UnexpectedToken { expected: Token::StringLiteral(_), got, span, context } =>
                (format!("expected a string {}, got '{}'", context, got), span),
            ParseError::UnexpectedToken { expected, got, span, context } =>
                (format!("expected '{}' {}, got '{}'", expected, context, got), span),
            ParseError::ExpectedDeclaration { got, span, context } =>
                (format!("expected declaration {}, got '{}'", context, got), span),
            ParseError::AmbiguousElse { span } =>
                ("this 'if' is the branch of an 'if' without braces, so it's unclear which one its 'else' belongs to, add braces".to_string(), span),
            ParseError::Lex(LexError { kind, span }) => {
                let message = match kind {
                    LexErrorKind::UnexpectedChar(c)      => format!("unexpected character '{}'", c),
                    LexErrorKind::UnterminatedString     => "unterminated string literal".to_string(),
                    LexErrorKind::NumberOutOfRange(num)  => format!("number '{}' doesn't fit into int64", num),
                    LexErrorKind::InvalidEscape(c)       => format!("unknown escape '\\{}', known are \\n \\t \\r \\0 \\\\ \\\" \\'", c),
                    LexErrorKind::InvalidChar            => "a character literal is one ASCII character or escape, like 'a' or '\\n'".to_string(),
                };
                (message, span)
            }
        };
        diagnostic::throw(message, Some(span), source)
    }
}

/// Turns source code into an abstract syntax tree of [`Stmt`]s.
///
/// Pulls tokens from a [`Lexer`] on demand while parsing.
pub struct Parser {
    lexer: Lexer,
    /// Whether `Name { ... }` may be parsed as a brace initializer.
    ///
    /// Turned off while parsing a `match` scrutinee, where the `{` after an
    /// identifier opens the match body instead. Save the old value and restore
    /// it afterwards rather than resetting to `true`, so nested contexts work.
    allow_brace_init: bool,
    /// Type parameters of the generic function being parsed. Type names
    /// matching one of them become [`Type::Param`].
    type_params: Vec<String>,
    /// Hidden type parameters created by `impl Trait` parameter types. Only
    /// `Some` while a function's parameter list is parsed, the only place
    /// `impl Trait` is allowed.
    impl_params: Option<Vec<TypeParam>>,
    /// Identifiers read as another name, see [`Parser::with_renames`].
    renames: HashMap<String, String>,
    /// The other way round: the written name of each renamed one, see [`Parser::written`].
    written_names: HashMap<String, String>,
    /// Whether the last consumed token was a `.` or `::`. The name after one
    /// is a field, method, variant or another module's item, never renamed.
    after_member: bool,
    /// How many `for` loops were parsed, each one's hidden iterator variable gets its own name.
    for_loops: usize,
}

impl Parser {
    /// Creates a parser for the source code in `string`. Every identifier
    /// that's a key of `renames` is read as its value, like `read` as
    /// `fs::read` in the standard library module `std::fs` (see
    /// [`Module::renames`](crate::module::Module::renames)). Names after a
    /// `.` or `::`, like `x.read` or `Kind::Name`, aren't renamed, and neither
    /// are those of variables, parameters, fields, variants and methods, see
    /// [`Parser::written`].
    pub fn with_renames(string: String, renames: HashMap<String, String>) -> Self {
        let written_names = renames.iter().map(|(written, renamed)| (renamed.clone(), written.clone())).collect();
        Self {
            lexer: Lexer::new(string), allow_brace_init: true, type_params: vec![], impl_params: None,
            renames, written_names, after_member: false, for_loops: 0,
        }
    }

    /// `name` as written, without the module's name the renaming gave it.
    ///
    /// Only names of top-level items get the module's name: types, called
    /// functions and paths like `Kind::Name`. A variable, parameter, field,
    /// variant or method with the same name as one, like a field `position`
    /// in a module with a `func position`, keeps the written name, also where
    /// it's used.
    fn written(&self, name: &str) -> String {
        self.written_names.get(name).cloned().unwrap_or_else(|| name.to_string())
    }

    /// `token` with its identifier renamed, see [`Parser::with_renames`].
    fn renamed(&self, token: Token) -> Token {
        match token {
            Token::Identifier(name) if !self.after_member => match self.renames.get(&name) {
                Some(renamed) => Token::Identifier(renamed.clone()),
                None => Token::Identifier(name),
            },
            other => other,
        }
    }

    /// Builds the abstract syntax tree by parsing the whole file.
    ///
    /// Skips import statements, since the [`ModuleGraph`](crate::module::ModuleGraph)
    /// already collected them.
    ///
    /// # Panics
    ///
    /// Panics if the file contains a syntax error.
    pub fn parse_file(&mut self) -> Vec<Stmt> {
        let mut ast = vec![];
        while let Some(stmt) = self.parse_statement(){
            if !matches!(stmt.kind, StmtKind::Import(_)) {
                ast.push(stmt);
            }
        }
        ast
    }

    /// Consumes the next token and checks that it has the same variant as `token`.
    ///
    /// Only the variant is compared, so `Token::Identifier(String::new())` matches
    /// any identifier. `context` describes where the token was expected and ends
    /// up in the error message.
    ///
    /// # Panics
    ///
    /// Panics if lexing fails or the token doesn't match `token`.
    fn expect(&mut self, token: Token, context: &'static str) -> (Token, Span) {
        let (got, span) = self.next_token();
        if discriminant(&got) == discriminant(&token) {
            return (got, span);
        }

        if matches!(got, Token::EOF) {
            ParseError::UnexpectedEOF { span, context }.throw(&self.lexer.source)
        } else {
            ParseError::UnexpectedToken { expected: token, got, span, context }.throw(&self.lexer.source)
        }
    }

    /// Consumes and returns the next token.
    ///
    /// # Panics
    ///
    /// Panics if lexing fails.
    fn next_token(&mut self) -> (Token, Span) {
        match self.lexer.get_next_token() {
            Ok((token, span)) => {
                let token = self.renamed(token);
                self.after_member = matches!(token, Token::Dot | Token::ColonColon);
                (token, span)
            }
            Err(e) => ParseError::Lex(e).throw(&self.lexer.source),
        }
    }

    /// Returns the next token without consuming it.
    ///
    /// # Panics
    ///
    /// Panics if lexing fails.
    fn peek(&mut self) -> (Token, Span) {
        match self.lexer.peek() {
            Ok((token, span)) => (self.renamed(token), span),
            Err(e) => ParseError::Lex(e).throw(&self.lexer.source),
        }
    }

    /// Consumes the next token without returning it.
    ///
    /// # Panics
    ///
    /// Panics if lexing fails.
    fn consume(&mut self) {
        self.next_token();
    }

    /// Returns the next token without consuming it, treating EOF as an error.
    ///
    /// Use this inside constructs that must be closed, like bodies and lists.
    /// `context` ends up in the error message.
    ///
    /// # Panics
    ///
    /// Panics if lexing fails or the next token is [`Token::EOF`].
    fn peek_or_eof(&mut self, context: &'static str) -> (Token, Span) {
        match self.peek() {
            (Token::EOF, span) => ParseError::UnexpectedEOF { span, context }.throw(&self.lexer.source),
            t => t,
        }
    }

    // --- Statement Parsing ---

    /// Parses the next statement.
    ///
    /// Returns `None` once the end of the file is reached.
    ///
    /// # Panics
    ///
    /// Panics if the statement contains a syntax error.
    pub fn parse_statement(&mut self) -> Option<Stmt> {
        let (cur, span) = match self.next_token() {
            (Token::EOF, _) => return None,
            t => t,
        };

        let kind = match cur {
            Token::Pub    => self.parse_pub(),
            Token::Func => StmtKind::Declaration(Declaration::new(
                self.parse_function_declaration(None, Visibility::Private),
                span.clone(),
                Visibility::Private
            )),
            Token::Extern => StmtKind::Declaration(Declaration::new(
                self.parse_extern_declaration(Visibility::Private),
                span.clone(),
                Visibility::Private
            )),
            Token::Class | Token::Struct => StmtKind::Declaration(Declaration::new(
                self.parse_class_declaration(matches!(cur, Token::Struct)),
                span.clone(),
                Visibility::Private
            )),
            Token::Enum => StmtKind::Declaration(Declaration::new(
                self.parse_enum_declaration(), 
                span.clone(), 
                Visibility::Private
            )),
            Token::Trait => StmtKind::Declaration(Declaration::new(
                self.parse_trait_declaration(),
                span.clone(),
                Visibility::Private
            )),
            // An impl is as visible as its trait, so it has no visibility of its own
            Token::Impl => StmtKind::Declaration(Declaration::new(
                self.parse_impl_declaration(),
                span.clone(),
                Visibility::Public
            )),
            Token::Let    => self.parse_variable(false),
            Token::Mut    => self.parse_variable(true),
            // A match on its own is an expression statement, without `;`
            Token::Match  => StmtKind::Expression(Expr::new(self.parse_match(), span.clone())),
            // An if on its own is an expression statement, without `;`
            Token::If     => StmtKind::Expression(Expr::new(self.parse_if(), span.clone())),
            Token::While  => self.parse_while(),
            Token::For    => self.parse_for(span.clone()),
            Token::Return => self.parse_return(),
            Token::Break => {
                self.expect(Token::Semicolon, "after 'break'");
                StmtKind::Break
            }
            Token::Continue => {
                self.expect(Token::Semicolon, "after 'continue'");
                StmtKind::Continue
            }
            Token::Import => self.parse_import(),
            other         => self.parse_expr_stmt(other, span.clone()),
        };
        Some(Stmt::new(kind, span, Type::Unknown))
    }

    /// Parses a public declaration. `pub` is already consumed.
    ///
    /// ```text
    /// pub func my_func() { ... }
    /// pub class World { ... }
    /// pub enum Color { ... }
    /// ```
    ///
    /// # Panics
    ///
    /// Panics if `pub` isn't followed by `func`, `class` or `enum`.
    fn parse_pub(&mut self) -> StmtKind {
        let (decl, span) = self.next_token();

        match decl {
            Token::Func => StmtKind::Declaration(Declaration::new(
                self.parse_function_declaration(None, Visibility::Public),
                span.clone(),
                Visibility::Public
            )),
            Token::Extern => StmtKind::Declaration(Declaration::new(
                self.parse_extern_declaration(Visibility::Public),
                span.clone(),
                Visibility::Public
            )),
            Token::Class | Token::Struct => StmtKind::Declaration(Declaration::new(
                self.parse_class_declaration(matches!(decl, Token::Struct)),
                span.clone(),
                Visibility::Public
            )),
            Token::Enum => StmtKind::Declaration(Declaration::new(
                self.parse_enum_declaration(), 
                span.clone(), 
                Visibility::Public
            )),
            Token::Trait => StmtKind::Declaration(Declaration::new(
                self.parse_trait_declaration(),
                span.clone(), 
                Visibility::Public
            )),
            other => 
                ParseError::ExpectedDeclaration { 
                    got: other, span, context: "after pub" 
                }.throw(&self.lexer.source)
        }
    }

    /// Parses an if expression. `if` is already consumed.
    ///
    /// ```text
    /// if condition { ... }
    /// if condition { ... } else { ... }
    /// if condition { ... } else if other { ... } else { ... }
    /// let x = if condition { 1 } else { 2 };
    /// ```
    ///
    /// A branch's last expression without `;` is its value, see
    /// [`Parser::parse_block_value`].
    ///
    /// # Panics
    ///
    /// Panics if the expression contains a syntax error.
    fn parse_if(&mut self) -> ExprKind {
        let condition = self.parse_condition();

        let then_block = self.parse_branch();

        // `if a if b x(); else y();`: the `else` could belong to either `if`
        if let [Stmt { kind: StmtKind::Expression(inner), span, .. }] = then_block.stmts.as_slice()
            && let ExprKind::If { else_block: Some(_), .. } = &inner.kind
        {
            ParseError::AmbiguousElse { span: span.clone() }.throw(&self.lexer.source)
        }

        let else_block = if matches!(self.peek().0, Token::Else) {
            self.consume(); // 'else'
            if matches!(self.peek().0, Token::If) {
                // `else if` is an else branch whose value is the next if
                let (_, if_span) = self.next_token();
                let nested = self.parse_if();
                Some(Block::of_value(Expr::new(nested, if_span)))
            } else {
                Some(self.parse_branch())
            }
        } else {
            None
        };

        ExprKind::If { condition: Box::new(condition), then_block, else_block }
    }

    /// Parses a branch of an `if`: a block `{ ... }`, or without braces a
    /// single statement like `panic("no file");`.
    ///
    /// # Panics
    ///
    /// Panics if the branch contains a syntax error.
    fn parse_branch(&mut self) -> Block {
        if matches!(self.peek_or_eof("in if branch").0, Token::LBrace) {
            self.consume(); // '{'
            return self.parse_block_value();
        }
        let statement = self.parse_statement().unwrap_or_else(|| {
            let span = self.peek().1;
            ParseError::UnexpectedEOF { span, context: "in if branch" }.throw(&self.lexer.source)
        });
        Block { stmts: vec![statement], value: None }
    }

    /// Parses a while loop. `while` is already consumed.
    ///
    /// # Panics
    ///
    /// Panics if the loop contains a syntax error.
    fn parse_while(&mut self) -> StmtKind {
        let condition = self.parse_condition();
        let body = self.parse_body();
        StmtKind::While { condition, body }
    }

    /// Parses a `for` loop. `for` is already consumed.
    ///
    /// ```text
    /// for x in values { ... }
    /// ```
    ///
    /// `values` is anything with a method `next(mut &self) -> Option<T>`. The loop
    /// becomes the same as
    ///
    /// ```text
    /// if true {
    ///     mut for$1 = values;
    ///     while true {
    ///         match for$1.next() {
    ///             Some(x) => { ... },
    ///             None => break,
    ///         }
    ///     }
    /// }
    /// ```
    ///
    /// where `for$1` can't be written, so the body can't touch it.
    ///
    /// # Panics
    ///
    /// Panics if the loop contains a syntax error.
    fn parse_for(&mut self, span: Span) -> StmtKind {
        let (binding, _) = self.expect(Token::Identifier(String::new()), "as variable of for loop");
        let binding = self.written(&binding.to_string());
        match self.next_token() {
            (Token::Identifier(word), _) if word == "in" => {}
            (got, span) => diagnostic::throw(format!("expected 'in' after the variable of a for loop, got '{}'", got), Some(span), &self.lexer.source),
        }
        let iterable = self.parse_condition();
        let body = self.parse_body();

        self.for_loops += 1;
        let iterator = format!("for${}", self.for_loops);
        let expr = |kind: ExprKind, span: &Span| Expr::new(kind, span.clone());
        let next = expr(ExprKind::FunctionCall {
            name: "next".to_string(),
            type_args: vec![],
            params: vec![],
            receiver: Some(Box::new(expr(ExprKind::Identifier(iterator.clone()), &iterable.span))),
            mangled: None,
        }, &iterable.span);
        // The value is bound to a hidden name first, then by a `let` written at the
        // `for`, which gives the variable its type in the editor
        let hidden = format!("{}$value", iterator);
        let mut body = body;
        body.insert(0, Stmt::new(StmtKind::Instantiation {
            name: binding,
            typedef: None,
            value: expr(ExprKind::Identifier(hidden.clone()), &span),
            mutable: false,
        }, span.clone(), Type::Unknown));
        let binding = hidden;
        let arm = |variant: &str, binding: Option<String>, stmts: Vec<Stmt>| MatchArm {
            pattern: Pattern::EnumVariant {
                enum_name: "Option".to_string(),
                variant: variant.to_string(),
                payload: binding.map(|name| Box::new(Pattern::name(&name, span.clone()))),
            },
            guard: None,
            block: Block { stmts, value: None },
            span: span.clone(),
        };
        let matched = expr(ExprKind::Match {
            scrutinee: Box::new(next),
            arms: vec![
                arm("Some", Some(binding), body),
                arm("None", None, vec![Stmt::new(StmtKind::Break, span.clone(), Type::Unknown)]),
            ],
        }, &span);
        let looped = StmtKind::While {
            condition: expr(ExprKind::Boolean(true), &span),
            body: vec![Stmt::new(StmtKind::Expression(matched), span.clone(), Type::Unknown)],
        };
        let iterator_span = iterable.span.clone();
        let declared = StmtKind::Instantiation { name: iterator, typedef: None, value: iterable, mutable: true };
        StmtKind::Expression(expr(ExprKind::If {
            condition: Box::new(expr(ExprKind::Boolean(true), &span)),
            then_block: Block {
                stmts: vec![
                    Stmt::new(declared, iterator_span, Type::Unknown),
                    Stmt::new(looped, span.clone(), Type::Unknown),
                ],
                value: None,
            },
            else_block: None,
        }, &span))
    }

    /// Parses the condition of an `if` or `while`.
    ///
    /// Disables brace initialization, otherwise the `{` in `if x { ... }` would
    /// be parsed as initializing `x`.
    ///
    /// # Panics
    ///
    /// Panics if the condition isn't a valid expression.
    fn parse_condition(&mut self) -> Expr {
        let prev_brace = self.allow_brace_init;
        self.allow_brace_init = false;
        let condition = self.next_expression();
        self.allow_brace_init = prev_brace;
        condition
    }

    /// Parses a match expression. `match` is already consumed.
    ///
    /// ```text
    /// match x { pattern => expr, pattern => { ...; value } }
    /// ```
    ///
    /// As a statement its value is unused, as part of an expression like
    /// `let y = match x { ... };` every arm gives one.
    ///
    /// Disables brace initialization while parsing the scrutinee, because
    /// otherwise the `{` in `match x { ... }` would be parsed as initializing `x`.
    ///
    /// # Panics
    ///
    /// Panics if the match contains a syntax error or the body isn't closed.
    fn parse_match(&mut self) -> ExprKind {
        let prev_brace = self.allow_brace_init;
        self.allow_brace_init = false;

        // scrutinee is the object that is being matched on
        let scrutinee = self.next_expression();
        self.allow_brace_init = prev_brace;

        self.expect(Token::LBrace, "at start of match body");

        let mut arms: Vec<MatchArm> = Vec::new();
        while !matches!(self.peek_or_eof("in match body"), (Token::RBrace, _)) {
            arms.push(self.parse_match_arm());
            if matches!(self.peek_or_eof("after match arm"), (Token::Comma, _)) {
                self.consume();
            }
        }
        self.expect(Token::RBrace, "at end of match body");
        ExprKind::Match { scrutinee: Box::new(scrutinee), arms }
    }

    /// Parses a single match arm, `pattern => body` or `pattern && guard => body`.
    ///
    /// The body is a single expression, which is the arm's value, a single
    /// `return value`, `break` or `continue`, or a block `{ ... }` whose last
    /// expression without `;` is the value.
    ///
    /// # Panics
    ///
    /// Panics if the arm contains a syntax error.
    fn parse_match_arm(&mut self) -> MatchArm {
        let (pattern, arm_span) = self.parse_pattern();
        // `Some(x) && x > 0 =>`, the arm only runs if the condition holds too
        let guard = if matches!(self.peek().0, Token::AndAnd) {
            self.consume(); // '&&'
            Some(Box::new(self.next_expression()))
        } else {
            None
        };
        self.expect(Token::ThickArrow, "after match pattern");

        let leaving = |stmt: Stmt| Block { stmts: vec![stmt], value: None };
        let block = match self.peek_or_eof("match arm body") {
            (Token::LBrace, _) => {
                self.consume(); // '{'
                self.parse_block_value()
            }
            (Token::Return, span) => {
                self.consume();
                leaving(Stmt::new(StmtKind::Return(self.parse_return_value()), span, Type::Unknown))
            }
            (Token::Break, span) => {
                self.consume();
                leaving(Stmt::new(StmtKind::Break, span, Type::Unknown))
            }
            (Token::Continue, span) => {
                self.consume();
                leaving(Stmt::new(StmtKind::Continue, span, Type::Unknown))
            }
            _ => Block::of_value(self.next_expression()),
        };

        MatchArm { pattern, guard, block, span: arm_span }
    }

    /// Parses a block `{ ... }` whose last expression without `;` is its value,
    /// like a match arm or a branch of an `if`. The `{` is consumed already,
    /// the `}` is consumed here.
    ///
    /// A trailing `if` with `else` or `match` is the value too. In the middle
    /// of the block they need no `;`, and an `if` without `else` is never a value.
    ///
    /// # Panics
    ///
    /// Panics if a statement contains a syntax error or the block isn't closed.
    fn parse_block_value(&mut self) -> Block {
        let mut stmts = Vec::new();
        loop {
            let (token, span) = self.peek_or_eof("in block");
            if matches!(token, Token::RBrace) {
                self.consume();
                return Block { stmts, value: None };
            }
            // Statements starting with a keyword are no values, everything else
            // is an expression that is the value if no `;` follows
            let starts_statement = matches!(token,
                Token::Let | Token::Mut | Token::While | Token::For | Token::Return | Token::Break
                | Token::Continue | Token::Func | Token::Class | Token::Struct | Token::Enum | Token::Trait | Token::Impl
                | Token::Pub | Token::Import);
            if starts_statement {
                stmts.push(self.parse_statement().expect("a statement follows, the token was peeked"));
                continue;
            }
            let expr = self.next_expression();
            if matches!(self.peek().0, Token::Bind) {
                let kind = self.parse_bind(expr);
                stmts.push(Stmt::new(kind, span, Type::Unknown));
                continue;
            }
            let block_like = matches!(expr.kind, ExprKind::If { .. } | ExprKind::Match { .. });
            let gives_no_value = matches!(expr.kind, ExprKind::If { else_block: None, .. });
            if matches!(self.peek().0, Token::RBrace) && !gives_no_value {
                self.consume();
                return Block { stmts, value: Some(Box::new(expr)) };
            }
            if block_like {
                if matches!(self.peek().0, Token::Semicolon) {
                    self.consume();
                }
                stmts.push(Stmt::new(StmtKind::Expression(expr), span, Type::Unknown));
                continue;
            }
            self.expect(Token::Semicolon, "after expression statement");
            stmts.push(Stmt::new(StmtKind::Expression(expr), span, Type::Unknown));
        }
    }

    /// Parses the payload `(pattern)` of an enum variant pattern, if there's
    /// one. Several patterns like `(w, h)` match a tuple payload.
    ///
    /// # Panics
    ///
    /// Panics if the parentheses don't hold patterns separated by commas.
    fn parse_variant_payload(&mut self) -> Option<Box<Pattern>> {
        if matches!(self.peek().0, Token::LBrace) && self.field_pattern_ahead() {
            return Some(Box::new(self.parse_field_pattern()));
        }
        if !matches!(self.peek().0, Token::LParen) {
            return None;
        }
        self.consume();
        let mut items = Vec::new();
        while !matches!(self.peek_or_eof("in variant pattern").0, Token::RParen) {
            items.push(self.parse_pattern().0);
            if !matches!(self.peek_or_eof("in variant pattern").0, Token::RParen) {
                self.expect(Token::Comma, "between the patterns of a variant");
            }
        }
        let (_, close) = self.expect(Token::RParen, "after variant pattern");
        let payload = match items.len() {
            0 => diagnostic::throw("a variant pattern needs a pattern in its parentheses, like `Some(x)`", Some(close), &self.lexer.source),
            1 => items.remove(0),
            _ => Pattern::Tuple(items),
        };
        Some(Box::new(payload))
    }

    /// Whether the `{` coming next after a variant in a pattern holds its named
    /// fields, like `Binary { lhs, .. }`, rather than opening the body after an
    /// `is`, like `if e is Light::Red { ... }`.
    /// Whether a lambda like `(x) => x * 2` starts here, the `(` is consumed
    /// already: its `)` is followed by `=>`.
    fn lambda_ahead(&mut self) -> bool {
        let checkpoint = self.lexer.checkpoint();
        let mut depth = 1;
        let is_lambda = loop {
            match self.lexer.get_next_token().map(|(t, _)| t) {
                Ok(Token::LParen) => depth += 1,
                Ok(Token::RParen) => {
                    depth -= 1;
                    if depth == 0 {
                        break matches!(self.lexer.get_next_token(), Ok((Token::ThickArrow, _)));
                    }
                }
                Ok(Token::EOF) | Err(_) => break false,
                Ok(_) => {}
            }
        };
        self.lexer.rewind(checkpoint);
        is_lambda
    }

    /// Parses a lambda `(x, y: int32) => value` or `(x) => { ... }`, the `(`
    /// is consumed already.
    ///
    /// # Panics
    ///
    /// Panics if the lambda contains a syntax error.
    fn parse_lambda(&mut self, span: Span) -> Expr {
        let mut params = Vec::new();
        while !matches!(self.peek_or_eof("in lambda parameters").0, Token::RParen) {
            let (token, param_span) = self.expect(Token::Identifier(String::new()), "as lambda parameter");
            let Token::Identifier(name) = token else { unreachable!() };
            let ty = if matches!(self.peek().0, Token::Colon) {
                self.consume(); // ':'
                Some(self.parse_type().0)
            } else {
                None
            };
            params.push(LambdaParam { name: self.written(&name), ty, span: param_span });
            if !matches!(self.peek_or_eof("in lambda parameters").0, Token::RParen) {
                self.expect(Token::Comma, "between lambda parameters");
            }
        }
        self.consume(); // ')'
        self.expect(Token::ThickArrow, "after lambda parameters");

        let prev_brace = self.allow_brace_init;
        self.allow_brace_init = true;
        let body = if matches!(self.peek_or_eof("lambda body").0, Token::LBrace) {
            self.consume(); // '{'
            self.parse_block_value()
        } else {
            Block::of_value(self.next_expression())
        };
        self.allow_brace_init = prev_brace;
        Expr::new(ExprKind::Lambda { params, body, captures: Vec::new(), by_ref: false }, span)
    }

    fn field_pattern_ahead(&mut self) -> bool {
        let checkpoint = self.lexer.checkpoint();
        self.consume(); // '{'
        let first = self.lexer.get_next_token().map(|(t, _)| t);
        let second = self.lexer.get_next_token().map(|(t, _)| t);
        let third = self.lexer.get_next_token().map(|(t, _)| t);
        self.lexer.rewind(checkpoint);
        match (first, second, third) {
            (Ok(Token::DotDot), _, _) => true,
            (Ok(Token::Identifier(_)), Ok(Token::Comma | Token::Colon), _) => true,
            // `{ x }` alone could be a body giving `x`, it's a pattern if a body or `=>` follows
            (Ok(Token::Identifier(_)), Ok(Token::RBrace), Ok(next)) =>
                matches!(next, Token::ThickArrow | Token::LBrace | Token::AndAnd | Token::OrOr | Token::RParen | Token::Question),
            _ => false,
        }
    }

    /// Parses the named fields of a variant pattern, `{ lhs, op: o, .. }`. The
    /// `{` is next.
    ///
    /// # Panics
    ///
    /// Panics if a field isn't a name, optionally with `: pattern`, or `..`
    /// isn't last.
    fn parse_field_pattern(&mut self) -> Pattern {
        self.consume(); // '{'
        let mut fields = Vec::new();
        let mut rest = false;
        while !matches!(self.peek_or_eof("in field pattern").0, Token::RBrace) {
            if matches!(self.peek().0, Token::DotDot) {
                let (_, span) = self.next_token();
                rest = true;
                if !matches!(self.peek_or_eof("in field pattern").0, Token::RBrace) {
                    diagnostic::throw("`..` stands for the other fields, it comes last", Some(span), &self.lexer.source);
                }
                break;
            }
            let (name, span) = self.expect(Token::Identifier("field".to_string()), "in field pattern");
            let name = self.written(&name.to_string());
            let pattern = if matches!(self.peek().0, Token::Colon) {
                self.consume();
                self.parse_pattern().0
            } else {
                Pattern::name(&name, span.clone())
            };
            fields.push((name, pattern, span));
            if !matches!(self.peek_or_eof("in field pattern").0, Token::RBrace) {
                self.expect(Token::Comma, "between the fields of a pattern");
            }
        }
        self.expect(Token::RBrace, "after field pattern");
        Pattern::Fields { fields, rest }
    }

    /// Parses the pattern of a match arm or an `is`.
    ///
    /// Supported patterns are the wildcard `_`, names, bool, int, char and
    /// string literals, enum variants like `Color::Red`, `Shape::Circle(c)`
    /// or `Some(Ok(x))` with a pattern for their payload, and list and tuple
    /// patterns.
    ///
    /// # Panics
    ///
    /// Panics if the next token can't start a pattern.
    fn parse_pattern(&mut self) -> (Pattern, Span) {
        let (first, span) = self.parse_single_pattern();
        if !matches!(self.peek().0, Token::BOr) {
            return (first, span);
        }
        // `Op::Add | Op::Sub`, any of them
        let mut alternatives = vec![first];
        while matches!(self.peek().0, Token::BOr) {
            self.consume();
            alternatives.push(self.parse_single_pattern().0);
        }
        (Pattern::Or(alternatives), span)
    }

    /// Parses one pattern of a `|`, see [`Parser::parse_pattern`].
    fn parse_single_pattern(&mut self) -> (Pattern, Span) {
        let (tok, span) = self.next_token();

        match tok {
            Token::Identifier(name) if name == "_" => (Pattern::Wildcard, span),
            // `mut errs`, a binding that can be changed
            Token::Mut => {
                let (name, name_span) = self.expect(Token::Identifier("name".to_string()), "after `mut` in a pattern");
                let binding = Pattern::name(&self.written(&name.to_string()), name_span);
                (Pattern::Mut(Box::new(binding)), span)
            }
            Token::Identifier(name) => {
                if matches!(self.peek().0, Token::ColonColon) {
                    // `Kind::Round`, or with the enum's module `shapes::Kind::Round`:
                    // the last name is the variant, the ones before it the enum
                    let mut path = vec![name];
                    while matches!(self.peek().0, Token::ColonColon) {
                        self.consume();
                        let (segment, _) = self.expect(
                            Token::Identifier("variant".to_string()),
                            "after '::' in pattern",
                        );
                        path.push(segment.to_string());
                    }
                    let variant = path.pop().expect("a path has a name after its `::`");
                    let payload = self.parse_variant_payload();
                    (Pattern::EnumVariant { enum_name: path.join("::"), variant, payload }, span)
                } else if let Some(enum_name) = prelude_variant_enum(&name) {
                    // `Ok(x)`, `Err(e)`, `Some(x)` and `None` need no `Result::` or `Option::`
                    let payload = self.parse_variant_payload();
                    (Pattern::EnumVariant { enum_name: enum_name.to_string(), variant: name, payload }, span)
                } else {
                    // A name the pattern binds, a variable
                    (Pattern::Literal(Expr::new(ExprKind::Identifier(self.written(&name)), span.clone())), span)
                }
            }
            Token::True  => (Pattern::Literal(Expr::new(ExprKind::Boolean(true),  span.clone())), span),
            Token::False => (Pattern::Literal(Expr::new(ExprKind::Boolean(false), span.clone())), span),
            Token::IntLiteral(v) => (Pattern::Literal(Expr::new(ExprKind::IntLiteral(v), span.clone())), span),
            Token::CharLiteral(v) => (Pattern::Literal(Expr::new(ExprKind::CharLiteral(v), span.clone())), span),
            Token::StringLiteral(s) => (Pattern::Literal(Expr::new(ExprKind::StringLiteral(s), span.clone())), span),
            Token::LBracket => (self.parse_list_pattern(), span),
            // `(a, b)`, the values of a tuple
            Token::LParen => {
                let mut items = Vec::new();
                while !matches!(self.peek_or_eof("in tuple pattern").0, Token::RParen) {
                    items.push(self.parse_pattern().0);
                    if !matches!(self.peek_or_eof("in tuple pattern").0, Token::RParen) {
                        self.expect(Token::Comma, "between tuple patterns");
                    }
                }
                self.expect(Token::RParen, "at end of tuple pattern");
                (Pattern::Tuple(items), span)
            }
            // Negative int literal, like `-2`
            Token::Minus => match self.next_token() {
                (Token::IntLiteral(v), _) => (Pattern::Literal(Expr::new(ExprKind::IntLiteral(-v), span.clone())), span),
                (other, other_span) =>
                    diagnostic::throw(format!("'-{}' is not a valid pattern", other), Some(other_span), &self.lexer.source),
            },
            other => diagnostic::throw(format!("'{}' is not a valid pattern", other), Some(span), &self.lexer.source),
        }
    }

    /// Parses a list pattern like `[first, ..rest, last]`, `[` is already consumed.
    ///
    /// Each item is a pattern of its own. One `..` or `..name` may stand for
    /// any number of items in between.
    ///
    /// # Panics
    ///
    /// Panics if an item isn't a pattern, there's more than one `..`, or the
    /// list isn't closed.
    fn parse_list_pattern(&mut self) -> Pattern {
        let mut before = Vec::new();
        let mut rest: Option<ListRest> = None;
        let mut after = Vec::new();
        while !matches!(self.peek_or_eof("in list pattern"), (Token::RBracket, _)) {
            if let (Token::DotDot, span) = self.peek() {
                self.consume(); // '..'
                if rest.is_some() {
                    diagnostic::throw("a list pattern can only have one '..'", Some(span), &self.lexer.source);
                }
                let binding = match self.peek().0 {
                    Token::Identifier(name) => {
                        self.consume();
                        Some(self.written(&name))
                    }
                    _ => None,
                };
                rest = Some(ListRest { binding, span, ty: Type::Unknown });
            } else {
                let (item, _) = self.parse_pattern();
                if rest.is_some() { after.push(item) } else { before.push(item) }
            }
            if !matches!(self.peek_or_eof("in list pattern"), (Token::RBracket, _)) {
                self.expect(Token::Comma, "between list pattern items");
            }
        }
        self.consume(); // ']'
        Pattern::List { before, rest, after }
    }

    // --- Declaration Parsing ---

    /// Parses a function declaration. `func` is already consumed.
    ///
    /// ```text
    /// func name(params) -> ReturnType { ... }
    /// ```
    ///
    /// `parent` is the name of the class when parsing a method.
    ///
    /// # Panics
    ///
    /// Panics if the declaration contains a syntax error.
    fn parse_function_declaration(&mut self, parent: Option<String>, visibility: Visibility) -> DeclarationKind {
        let (name, _) = self.expect(Token::Identifier(String::new()), "in function declaration");
        // A method keeps its name, only top-level functions get the module's name
        let name = match parent {
            Some(_) => Token::Identifier(self.written(&name.to_string())),
            None => name,
        };
        let mut type_params = self.parse_optional_type_params();

        // The type parameters are only known inside this function, together
        // with those of a generic class around it
        let outer_type_params = self.enter_type_params(&type_params);

        self.impl_params = Some(Vec::new());
        let mut params = self.parse_params(parent.as_deref());
        type_params.extend(self.impl_params.take().unwrap_or_default());

        let return_type = self.parse_return_type();
        let body = self.parse_function_body(&return_type);
        self.type_params = outer_type_params;
        for param in params.iter_mut().filter(|p| matches!(p.ty, Type::Function { .. })) {
            param.only_called = only_calls(&body, &param.name);
        }

        DeclarationKind::Function {
            name: name.to_string(),
            type_params,
            params,
            body: Some(body),
            return_type,
            parent,
            mangled: None,
            visibility,
            external: None,
        }
    }

    /// Parses a C function declaration. `extern` is already consumed.
    ///
    /// ```text
    /// extern func strlen(text: String) -> uint64;
    /// extern "exit" func c_exit(code: int32);
    /// extern "printf" func printf(format: String, ..) -> int32;
    /// ```
    ///
    /// The string is the C function's name, the declared name by default.
    /// A trailing `..` lets it take more arguments, like C's `...`.
    ///
    /// # Panics
    ///
    /// Panics if the declaration contains a syntax error.
    fn parse_extern_declaration(&mut self, visibility: Visibility) -> DeclarationKind {
        // `extern type LLVMModuleRef;` and `extern link "LLVM";`
        if let (Token::Identifier(word), _) = self.peek() {
            if word == "type" {
                self.consume();
                let (name, _) = self.expect(Token::Identifier(String::new()), "after 'extern type'");
                let name = name.to_string();
                // `extern type IntType: Type`, a more specific kind of `Type`
                let base = if matches!(self.peek().0, Token::Colon) {
                    self.consume(); // ':'
                    let (base, _) = self.expect(Token::Identifier(String::new()), "as the extern type it's a kind of");
                    Some(base.to_string())
                } else {
                    None
                };
                // Methods like a class's, `self` is the handle
                let mut methods = Vec::new();
                if matches!(self.peek().0, Token::LBrace) {
                    self.consume(); // '{'
                    while !matches!(self.peek_or_eof("in extern type body").0, Token::RBrace) {
                        let visibility = if matches!(self.peek().0, Token::Pub) {
                            self.consume();
                            Visibility::Public
                        } else {
                            Visibility::Private
                        };
                        let (_, func_span) = self.expect(Token::Func, "in extern type body");
                        let method = self.parse_function_declaration(Some(name.clone()), visibility.clone());
                        methods.push(Declaration::new(method, func_span, visibility));
                    }
                    self.expect(Token::RBrace, "at end of extern type body");
                } else {
                    self.expect(Token::Semicolon, "after extern type declaration");
                }
                return DeclarationKind::Extern(ExternItem::Type { name, base, methods });
            }
            if word == "link" {
                self.consume();
                let (Token::StringLiteral(library), _) = self.expect(Token::StringLiteral(String::new()), "after 'extern link'") else { unreachable!() };
                self.expect(Token::Semicolon, "after extern link");
                return DeclarationKind::Extern(ExternItem::Link(library));
            }
        }
        let symbol = match self.peek().0 {
            Token::StringLiteral(symbol) => {
                self.consume();
                Some(symbol)
            }
            _ => None,
        };
        self.expect(Token::Func, "after 'extern'");
        let (name, _) = self.expect(Token::Identifier(String::new()), "in extern function declaration");
        let name = name.to_string();

        self.expect(Token::LParen, "at start of parameter list");
        let mut params = Vec::new();
        let mut variadic = false;
        while !matches!(self.peek_or_eof("while parsing parameters"), (Token::RParen, _)) {
            if let (Token::DotDot, _) = self.peek() {
                self.consume();
                variadic = true;
                break;
            }
            params.push(self.parse_param(None));
            if !matches!(self.peek_or_eof("after parameter"), (Token::RParen, _)) {
                self.expect(Token::Comma, "between parameters");
            }
        }
        self.expect(Token::RParen, "at end of parameter list");
        let return_type = self.parse_return_type();
        self.expect(Token::Semicolon, "after extern function declaration");

        DeclarationKind::Function {
            name: name.clone(),
            type_params: vec![],
            params,
            body: None,
            return_type,
            parent: None,
            mangled: None,
            visibility,
            // The C function's name is the one written, without the module's name
            external: Some(Extern {
                symbol: symbol.unwrap_or_else(|| name.rsplit_once("::").map_or(name.clone(), |(_, written)| written.to_string())),
                variadic,
            }),
        }
    }

    /// Parses the type parameters `<T: Show + Clone, U>` of a generic function, starting at `<`.
    ///
    /// # Panics
    ///
    /// Panics if the list contains anything but names with optional trait bounds.
    fn parse_type_params(&mut self) -> Vec<TypeParam> {
        self.expect(Token::Lt, "at start of type parameter list");

        let mut params = Vec::new();
        while !matches!(self.peek_or_eof("in type parameter list"), (Token::Gt, _)) {
            let (name, _) = self.expect(Token::Identifier(String::new()), "as type parameter name");
            let bounds = if matches!(self.peek().0, Token::Colon) {
                self.consume(); // ':'
                self.parse_trait_bounds()
            } else {
                vec![]
            };
            params.push(TypeParam { name: name.to_string(), bounds });

            if !matches!(self.peek_or_eof("in type parameter list"), (Token::Gt, _)) {
                self.expect(Token::Comma, "between type parameters");
            }
        }
        self.expect(Token::Gt, "at end of type parameter list");
        params
    }

    /// Parses trait names joined with `+`, like `Show + Clone`.
    ///
    /// # Panics
    ///
    /// Panics if a bound isn't a name.
    fn parse_trait_bounds(&mut self) -> Vec<String> {
        let mut bounds = Vec::new();
        loop {
            let (bound, _) = self.expect(Token::Identifier(String::new()), "as trait bound");
            bounds.push(bound.to_string());
            if !matches!(self.peek().0, Token::Plus) {
                return bounds;
            }
            self.consume(); // '+'
        }
    }

    /// Parses a trait declaration `trait Name { ... }`. `trait` is already consumed.
    ///
    /// ```text
    /// trait Shape {
    ///     func area(&self) -> float64;
    ///     pub func describe(&self) { ... }
    /// }
    /// ```
    ///
    /// # Panics
    ///
    /// Panics if the declaration contains a syntax error or the body isn't closed.
    fn parse_trait_declaration(&mut self) -> DeclarationKind {
        let (name, _) = self.expect(Token::Identifier(String::new()), "in trait declaration");
        let name = name.to_string();
        // `trait Iterator<T>`, its methods can use `T`
        let type_params = self.parse_optional_type_params();
        let outer_type_params = self.enter_type_params(&type_params);
        self.expect(Token::LBrace, "at start of trait body");

        let mut methods = vec![];
        while !matches!(self.peek_or_eof("in trait body"), (Token::RBrace, _)) {
            let mut visibility = Visibility::Private;
            if matches!(self.peek().0, Token::Pub) {
                visibility = Visibility::Public;
                self.consume();
            }

            let (_, func_span) = self.expect(Token::Func, "in trait body");
            let method = self.parse_trait_method(&name, visibility.clone());
            methods.push(Declaration::new(method, func_span, visibility));
        }
        self.expect(Token::RBrace, "at end of trait body");
        self.type_params = outer_type_params;

        DeclarationKind::Trait { name, type_params, methods }
    }

    /// Parses an impl block `impl Trait for Type { ... }`, or `impl Type { ... }`
    /// adding methods to a type declared elsewhere. `impl` is already consumed.
    ///
    /// ```text
    /// impl Shape for Circle {
    ///     func area(&self) -> float64 { ... }
    /// }
    /// impl String {
    ///     pub func shout(&self) -> String { ... }
    /// }
    /// ```
    ///
    /// A generic impl like `impl<T> Iterator<T> for VectorIter<T> { ... }`
    /// applies to every instance of the target.
    ///
    /// Every method needs a body. The second form has an empty `trait_name`,
    /// see [`desugar_inherent_impls`].
    ///
    /// # Panics
    ///
    /// Panics if the impl contains a syntax error or the body isn't closed.
    fn parse_impl_declaration(&mut self) -> DeclarationKind {
        let type_params = self.parse_optional_type_params();
        // The type parameters are known in the trait, the target and the methods
        let outer_type_params = self.enter_type_params(&type_params);
        let (first, _) = self.parse_type();
        let (trait_name, trait_args, target) = if matches!(self.peek().0, Token::For) {
            self.consume();
            let (trait_name, trait_args) = match first {
                Type::Class(name) | Type::Object(name) => (name, vec![]),
                Type::Generic { name, args } => (name, args),
                other => diagnostic::throw(format!("expected a trait name in impl, got '{}'", other), Some(self.peek().1), &self.lexer.source),
            };
            (trait_name, trait_args, self.parse_type().0)
        } else {
            (String::new(), vec![], first)
        };
        // Sema gives `self` the real target type, this is only a placeholder
        let target_name = target.to_string();
        self.expect(Token::LBrace, "at start of impl body");

        let mut methods = vec![];
        while !matches!(self.peek_or_eof("in impl body"), (Token::RBrace, _)) {
            let peek = self.peek_or_eof("at function visibility").0;
            let visibility: Visibility = if peek == Token::Pub { 
                self.consume();
                Visibility::Public
            } else { 
                Visibility::Private 
            };
            let (_, func_span) = self.expect(Token::Func, "in impl body");
            // Methods of a trait impl are as visible as the trait, others need `pub`
            let method_visibility = if trait_name.is_empty() { visibility.clone() } else { Visibility::Public };
            let method = self.parse_function_declaration(Some(target_name.clone()), method_visibility);
            methods.push(Declaration::new(method, func_span, visibility));
        }
        self.expect(Token::RBrace, "at end of impl body");
        self.type_params = outer_type_params;

        DeclarationKind::Impl { trait_name, trait_args, type_params, target, methods }
    }

    /// Parses a method of the trait `trait_name`. `func` is already consumed.
    ///
    /// Unlike other functions, a trait method may end with `;` instead of a body.
    /// It may return `impl Trait`, a type each impl picks, like
    /// `func iter(&self) -> impl Iterator<T>;`. Such a method has no body.
    ///
    /// # Panics
    ///
    /// Panics if the method contains a syntax error.
    fn parse_trait_method(&mut self, trait_name: &str, visibility: Visibility) -> DeclarationKind {
        let (name, _) = self.expect(Token::Identifier(String::new()), "in trait method");
        let name = Token::Identifier(self.written(&name.to_string()));
        let params = self.parse_params(Some(trait_name));
        let return_type = if matches!(self.peek().0, Token::Arrow) {
            self.consume(); // '->'
            if matches!(self.peek().0, Token::Impl) {
                let (_, span) = self.next_token(); // 'impl'
                let (bound, _) = self.parse_type();
                if matches!(self.peek().0, Token::LBrace) {
                    diagnostic::throw(
                        format!("'{}' returns 'impl', so each impl writes it, it can't have a body here", name),
                        Some(span),
                        &self.lexer.source,
                    );
                }
                Some(Type::Opaque(Box::new(bound)))
            } else {
                Some(self.parse_type().0)
            }
        } else {
            None
        };
        let body = if matches!(self.peek().0, Token::LBrace) {
            Some(self.parse_function_body(&return_type))
        } else {
            self.expect(Token::Semicolon, "after trait method without body");
            None
        };

        DeclarationKind::Function {
            name: name.to_string(),
            type_params: vec![],
            params,
            body,
            return_type,
            parent: Some(trait_name.to_string()),
            mangled: None,
            visibility,
            external: None,
        }
    }

    /// Parses an optional `-> Type` return type.
    ///
    /// Returns `None` if the next token isn't `->`.
    ///
    /// # Panics
    ///
    /// Panics if `->` isn't followed by a type.
    fn parse_return_type(&mut self) -> Option<Type> {
        if !matches!(self.peek().0, Token::Arrow) {
            return None;
        }
        self.consume(); // consume '->'
        // `-> exit` for a function that never comes back. Only here `exit` is no
        // name, so functions can still be called `exit`, like `process::exit`,
        // whose module renames it
        if let Token::Identifier(name) = &self.peek().0 {
            if name == "exit" || self.renames.get("exit") == Some(name) {
                self.consume();
                return Some(Type::Exit);
            }
        }
        let ty = self.parse_type();
        Some(ty.0)
    }

    /// Consumes the next token as an identifier expression.
    ///
    /// # Panics
    ///
    /// Panics if the next token isn't an identifier.
    fn next_identifier(&mut self, context: &'static str) -> Expr {
        let (cur, span) = self.next_token();

        match cur {
            Token::Identifier(name) => Expr::new(ExprKind::Identifier(name), span),
            t => ParseError::UnexpectedToken { expected: Token::Identifier("".to_string()), got: t, span, context }.throw(&self.lexer.source)
        }
    }

    /// Parses a block `{ ... }` of statements.
    ///
    /// # Panics
    ///
    /// Panics if a statement contains a syntax error or the block isn't closed.
    fn parse_body(&mut self) -> Vec<Stmt> {
        self.expect(Token::LBrace, "at start of body");

        let mut body: Vec<Stmt> = Vec::new();
        while !matches!(self.peek_or_eof("while parsing body"), (Token::RBrace, _)) {
            match self.parse_statement() {
                Some(s) => body.push(s),
                None => {
                    let span = self.peek().1;
                    ParseError::UnexpectedEOF { span, context: "while parsing body" }.throw(&self.lexer.source)
                }
            }
        }

        self.expect(Token::RBrace, "at end of body");
        body
    }

    /// Parses the body of a function returning `return_type`. Like in Rust, a
    /// last expression without `;` is the value it returns: `Ok(x)` at the
    /// end is `return Ok(x);`. An `if` or `match` there is left to sema,
    /// which knows whether its arms return already.
    ///
    /// # Panics
    ///
    /// Panics if the body contains a syntax error.
    fn parse_function_body(&mut self, return_type: &Option<Type>) -> Vec<Stmt> {
        self.expect(Token::LBrace, "at start of body");
        let Block { mut stmts, value } = self.parse_block_value();
        if let Some(value) = value {
            let span = value.span.clone();
            let returns = return_type.as_ref().is_some_and(|ty| *ty != Type::Void);
            let block_like = matches!(value.kind, ExprKind::If { .. } | ExprKind::Match { .. });
            let kind = if returns && !block_like { StmtKind::Return(*value) } else { StmtKind::Expression(*value) };
            stmts.push(Stmt::new(kind, span, Type::Unknown));
        }
        stmts
    }

    /// Parses a return statement `return expr;`. `return` is already consumed.
    ///
    /// # Panics
    ///
    /// Panics if the value is missing or isn't followed by `;`.
    fn parse_return(&mut self) -> StmtKind {
        let expr = self.parse_return_value();
        self.expect(Token::Semicolon, "after return value");
        StmtKind::Return(expr)
    }

    /// Parses what follows `return`: its value, or the empty value `()` if
    /// there's none, like in `return;` or a match arm `A => return,`.
    fn parse_return_value(&mut self) -> Expr {
        match self.peek() {
            (Token::Semicolon | Token::Comma | Token::RBrace, span) => Expr::new(ExprKind::Tuple(Vec::new()), span),
            _ => self.next_expression(),
        }
    }

    /// Parses an import statement. `import` is already consumed.
    ///
    /// # Panics
    ///
    /// Panics if the module path is invalid or isn't followed by `;`.
    fn parse_import(&mut self) -> StmtKind {
        let module = self.parse_module_import();
        self.expect(Token::Semicolon, "after import");
        StmtKind::Import(module)
    }

    /// Parses the module path of an import.
    ///
    /// ```text
    /// math
    /// math::vector
    /// math::{add, sub}
    /// ```
    ///
    /// An item list `{ ... }` ends the path.
    ///
    /// # Panics
    ///
    /// Panics if the path contains anything other than identifiers, `::` and
    /// a trailing item list.
    fn parse_module_import(&mut self) -> Expr {
        let (first_tok, first_span) = self.expect(
            Token::Identifier(String::new()),
            "at start of module path",
        );
        let first_name = match first_tok {
            Token::Identifier(n) => n,
            _ => unreachable!(),
        };

        let mut module_path: Vec<Expr> =
            vec![Expr::new(ExprKind::Identifier(first_name.clone()), first_span.clone())];
        let mut objects: Option<Vec<Expr>> = None;
        let mut name = first_name;

        while matches!(self.peek().0, Token::ColonColon) {
            self.consume(); // '::'

            if matches!(self.peek_or_eof("after '::' in module path"), (Token::LBrace, _)) {
                self.consume(); // '{'
                let mut list: Vec<Expr> = Vec::new();
                while !matches!(self.peek_or_eof("in import list"), (Token::RBrace, _)) {
                    let (tok, span) = self.expect(
                        Token::Identifier(String::new()),
                        "in import list",
                    );
                    let name = match tok {
                        Token::Identifier(n) => n,
                        _ => unreachable!(),
                    };
                    list.push(Expr::new(ExprKind::Identifier(name), span));
                    if !matches!(self.peek_or_eof("in import list"), (Token::RBrace, _)) {
                        self.expect(Token::Comma, "between imported items");
                    }
                }
                self.expect(Token::RBrace, "at end of import list");
                objects = Some(list);
                break;
            }

            let (tok, span) = self.expect(
                Token::Identifier(String::new()),
                "after '::' in module path",
            );
            name = tok.to_string().clone();
            module_path.push(Expr::new(ExprKind::Identifier(name.clone()), span));
        }

        Expr::new(
            ExprKind::ModuleImport { name: name, module: module_path, objects },
            first_span,
        )
    }

    /// Parses a class declaration `class Name { ... }`, or `struct Name { ... }`
    /// with `is_struct`. The keyword is already consumed.
    ///
    /// # Panics
    ///
    /// Panics if the declaration contains a syntax error.
    fn parse_class_declaration(&mut self, is_struct: bool) -> DeclarationKind {
        // `String` is a keyword, its class is declared in the prelude
        let name_span = self.peek().1;
        let name = if matches!(self.peek().0, Token::StringTy) {
            self.consume();
            "String".to_string()
        } else {
            self.expect(Token::Identifier(String::new()), "in class declaration").0.to_string()
        };
        let type_params = self.parse_optional_type_params();

        // The type parameters are known in the whole class, fields and methods
        let outer_type_params = self.enter_type_params(&type_params);
        let (fields, methods) = self.parse_class_body(name.clone(), name_span);
        self.type_params = outer_type_params;

        DeclarationKind::Class { name, type_params, fields, methods, is_struct }
    }

    /// Parses type parameters `<...>` if the next token is `<`, returns none otherwise.
    ///
    /// # Panics
    ///
    /// Panics if the list contains a syntax error.
    fn parse_optional_type_params(&mut self) -> Vec<TypeParam> {
        if matches!(self.peek().0, Token::Lt) {
            self.parse_type_params()
        } else {
            vec![]
        }
    }

    /// Adds `type_params` to the type parameters in scope, and returns the
    /// previous ones to restore when leaving the declaration.
    fn enter_type_params(&mut self, type_params: &[TypeParam]) -> Vec<String> {
        let mut names = self.type_params.clone();
        names.extend(type_params.iter().map(|p| p.name.clone()));
        std::mem::replace(&mut self.type_params, names)
    }

    /// Parses a class body `{ ... }` into its fields and methods.
    ///
    /// # Panics
    ///
    /// Panics if the body contains a syntax error or isn't closed.
    ///
    /// Without a `Constructor`, the class gets one taking the fields without a
    /// default in order, so `Point(1, 2)` sets `x` and `y`. `Constructor { ... }`
    /// takes the same parameters and runs its body after setting them.
    /// `name_span` is where the class's name is, for the constructor made for it.
    fn parse_class_body(&mut self, class_name: String, name_span: Span) -> (Vec<Field>, Vec<Declaration>) {
        self.expect(Token::LBrace, "at start of class body");

        let mut fields: Vec<Field> = Vec::new();
        let mut methods: Vec<Declaration> = Vec::new();
        // The `Constructor { ... }` without parameters, by its index in `methods`
        let mut from_fields: Option<usize> = None;
        while !matches!(self.peek_or_eof("while parsing class body"), (Token::RBrace, _)) {
            self.parse_class_body_stmt(&class_name, &mut fields, &mut methods, &mut from_fields);
        }
        self.expect(Token::RBrace, "at end of class body");

        let has_constructor = methods.iter().any(|m| matches!(&m.kind, DeclarationKind::Function { name, .. } if *name == class_name));
        if from_fields.is_none() && has_constructor {
            return (fields, methods);
        }
        // Every field without a default is a parameter of the same name, and gets its value
        let mut params = Vec::new();
        for field in fields.iter_mut().filter(|f| f.value.is_none()) {
            params.push(Param { name: field.name.clone(), ty: field.ty.clone(), ty_span: field.ty_span.clone(), value: None, mutable: false, refine: None, only_called: false });
            field.value = Some(Box::new(Expr::new(ExprKind::Identifier(field.name.clone()), field.ty_span.clone())));
        }
        match from_fields {
            Some(index) => {
                if let DeclarationKind::Function { params: own, .. } = &mut methods[index].kind {
                    *own = params;
                }
            }
            None => {
                let constructor = DeclarationKind::Function {
                    name: class_name.clone(),
                    type_params: vec![],
                    params,
                    body: None,
                    return_type: None,
                    parent: None,
                    mangled: None,
                    visibility: Visibility::Public,
                    external: None,
                };
                methods.push(Declaration::new(constructor, name_span, Visibility::Private));
            }
        }
        (fields, methods)
    }

    /// Parses one field, constructor or method of a class body, optionally
    /// prefixed with `pub`, and pushes it to `fields` or `methods`.
    ///
    /// # Panics
    ///
    /// Panics if the item contains a syntax error, or if a constructor is
    /// marked `pub` (constructors are always public).
    fn parse_class_body_stmt(&mut self, class_name: &String, fields: &mut Vec<Field>, methods: &mut Vec<Declaration>, from_fields: &mut Option<usize>) {
        let mut visibility = Visibility::Private;
        if matches!(self.peek().0, Token::Pub) {
            self.consume();
            visibility = Visibility::Public;
        }

        let (next, next_span) = self.peek_or_eof("while parsing class body");
        match next {
            Token::Identifier(_) => {
                let field = self.parse_field(visibility);
                fields.push(field);
                self.expect(Token::Semicolon, "after class field");
            }
            Token::Constructor => {
                if matches!(visibility, Visibility::Public) {
                    diagnostic::throw("constructors are always public, `pub` is redundant", Some(next_span), &self.lexer.source);
                }
                self.consume(); // consume 'Constructor'
                // `Constructor { ... }` takes the fields, its parameters are filled in with the class
                if matches!(self.peek().0, Token::LBrace) {
                    *from_fields = Some(methods.len());
                    let body = self.parse_body();
                    let decl_kind = DeclarationKind::Function {
                        name: class_name.to_string(),
                        type_params: vec![],
                        params: vec![],
                        body: Some(body),
                        return_type: None,
                        parent: None,
                        mangled: None,
                        visibility: Visibility::Public,
                        external: None,
                    };
                    methods.push(Declaration::new(decl_kind, next_span, Visibility::Private));
                    return;
                }
                let decl_kind = self.parse_constructor(&class_name);
                methods.push(Declaration::new(decl_kind, next_span, Visibility::Private));
            }
            Token::Func => {
                self.consume(); // consume 'func'
                let decl_kind = self.parse_function_declaration(Some(class_name.clone()), visibility);
                methods.push(Declaration::new(decl_kind, next_span, Visibility::Private));
            }
            tok => ParseError::UnexpectedToken {
                expected: Token::Identifier("field or method".to_string()),
                got: tok,
                span: next_span,
                context: "in class body",
            }.throw(&self.lexer.source),
        }
    }

    /// Parses a class field `name: Type` with an optional `= default` value.
    ///
    /// The trailing `;` is left for the caller.
    ///
    /// # Panics
    ///
    /// Panics if the name isn't an identifier or the type is missing.
    fn parse_field(&mut self, visibility: Visibility) -> Field {
        let first_param = self.next_expression();
        let name = match first_param.kind {
            ExprKind::Identifier(name) => name.to_string(),
            _ => ParseError::ParamTypeNotAllowed { span: first_param.span }.throw(&self.lexer.source)
        };

        self.expect(Token::Colon, "after parameter name");
        let (ty, ty_span) = self.parse_type();

        let mut default_value = None;
        if matches!(self.peek().0, Token::Assign) {
            self.consume(); // consume '='
            default_value = Some(Box::new(self.next_expression()));
        }

        Field {
            name: name.to_string(),
            ty,
            ty_span,
            value: default_value,
            visibility: visibility
        }
    }

    /// Parses a type, like `int32`, `&String` or a class name.
    ///
    /// Identifiers become [`Type::Class`], `&` wraps the inner type in [`Type::Ref`].
    ///
    /// # Panics
    ///
    /// Panics if the next token isn't a type.
    fn parse_type(&mut self) -> (Type, Span) {
        let (mut ty, span) = self.parse_base_type();
        // `int32[3]` is an array of 3 `int32`s, `int32[2][3]` 2 arrays of 3
        let mut lengths = Vec::new();
        while matches!(self.peek().0, Token::LBracket) {
            self.consume(); // '['
            let len = match self.next_token() {
                (Token::IntLiteral(n), _) if n >= 0 => n as u64,
                (got, span) => ParseError::UnexpectedToken {
                    expected: Token::IntLiteral(0),
                    got,
                    span,
                    context: "as array length",
                }.throw(&self.lexer.source),
            };
            self.expect(Token::RBracket, "after array length");
            lengths.push(len);
        }
        // The first length is the outermost one
        for len in lengths.into_iter().rev() {
            ty = Type::Array(Box::new(ty), len);
        }
        (ty, span)
    }

    /// Parses a type without an array suffix, see [`Parser::parse_type`].
    fn parse_base_type(&mut self) -> (Type, Span) {
        let (tok, span) = self.peek_or_eof("as parameter type");
        match tok {
            // `(T, U)`, a tuple
            Token::LParen => {
                self.consume(); // '('
                let mut types = Vec::new();
                while !matches!(self.peek_or_eof("in tuple type").0, Token::RParen) {
                    types.push(self.parse_type().0);
                    if !matches!(self.peek_or_eof("in tuple type").0, Token::RParen) {
                        self.expect(Token::Comma, "between tuple types");
                    }
                }
                self.expect(Token::RParen, "at end of tuple type");
                (Type::Tuple(types), span)
            }
            // `func(T, U) -> R`, a function value. Without `-> R` it gives nothing
            Token::Func => {
                self.consume(); // 'func'
                self.expect(Token::LParen, "after 'func' in function type");
                let mut params = Vec::new();
                while !matches!(self.peek_or_eof("in function type").0, Token::RParen) {
                    params.push(self.parse_type().0);
                    if !matches!(self.peek_or_eof("in function type").0, Token::RParen) {
                        self.expect(Token::Comma, "between parameter types");
                    }
                }
                self.expect(Token::RParen, "at end of function parameter types");
                let ret = if matches!(self.peek().0, Token::Arrow) {
                    self.consume(); // '->'
                    self.parse_type().0
                } else {
                    Type::Void
                };
                (Type::Function { params, ret: Box::new(ret) }, span)
            }
            Token::BAnd => {
                self.consume(); // '&'
                // `&[T]`, a slice of any length
                if matches!(self.peek().0, Token::LBracket) {
                    self.consume(); // '['
                    let (element, element_span) = self.parse_type();
                    self.expect(Token::RBracket, "at end of slice type");
                    return (Type::Slice(Box::new(element)), element_span);
                }
                let (inner, inner_span) = self.parse_type();
                (Type::Ref(Box::new(inner)), inner_span)
            }
            Token::Identifier(_) => {
                let (tok, ty_span) = self.expect(Token::Identifier("param type".to_string()), "as parameter type");
                let mut name = match tok {
                    Token::Identifier(n) => n,
                    _ => unreachable!(),
                };
                // A type of a module, like `env::Args`
                if matches!(self.peek().0, Token::ColonColon) {
                    self.consume(); // '::'
                    let (item, _) = self.expect(Token::Identifier(String::new()), "after '::' in type");
                    name = format!("{}::{}", name, item);
                }
                let ty = if self.type_params.contains(&name) {
                    Type::Param(name)
                } else if matches!(self.peek().0, Token::Lt) {
                    // A generic class or enum with type arguments, like `Box<int32>`
                    self.consume(); // '<'
                    let mut args = Vec::new();
                    while !matches!(self.peek_or_eof("in type argument list"), (Token::Gt, _)) {
                        args.push(self.parse_type().0);
                        if !matches!(self.peek_or_eof("in type argument list"), (Token::Gt, _)) {
                            self.expect(Token::Comma, "between type arguments");
                        }
                    }
                    self.expect(Token::Gt, "at end of type argument list");
                    Type::Generic { name, args }
                } else {
                    Type::Class(name)
                };
                (ty, ty_span)
            }
            // `impl Show` is a hidden type parameter `<T: Show>` of the function
            Token::Impl => {
                self.consume(); // 'impl'
                let bounds = self.parse_trait_bounds();
                let Some(impl_params) = self.impl_params.as_mut() else {
                    diagnostic::throw("'impl Trait' is only allowed as a parameter type", Some(span), &self.lexer.source)
                };

                // Every `impl Trait` parameter is its own type parameter, even with the same bounds
                let base = format!("impl {}", bounds.join(" + "));
                let mut name = base.clone();
                let mut n = 2;
                while impl_params.iter().any(|p| p.name == name) {
                    name = format!("{}#{}", base, n);
                    n += 1;
                }
                impl_params.push(TypeParam { name: name.clone(), bounds });
                (Type::Param(name), span)
            }
            tok if tok.is_type_keyword() => {
                self.consume();
                (tok.to_type(), span)
            }
            tok => diagnostic::throw(format!("expected a type, got '{}'", tok), Some(span), &self.lexer.source),
        }
    }

    /// Tries to parse a type without consuming anything that isn't one.
    ///
    /// Returns `None` if the next token can't start a type. Unlike
    /// [`Parser::parse_type`] this never panics, so callers can back off.
    fn try_parse_type(&mut self) -> Option<Type> {
        let mut ty = self.try_parse_base_type()?;
        let mut lengths = Vec::new();
        while matches!(self.peek().0, Token::LBracket) {
            self.consume(); // '['
            let (Token::IntLiteral(len), _) = self.next_token() else { return None };
            if len < 0 || !matches!(self.next_token().0, Token::RBracket) {
                return None;
            }
            lengths.push(len as u64);
        }
        for len in lengths.into_iter().rev() {
            ty = Type::Array(Box::new(ty), len);
        }
        Some(ty)
    }

    /// Tries to parse a type without an array suffix, see [`Parser::try_parse_type`].
    fn try_parse_base_type(&mut self) -> Option<Type> {
        match self.peek().0 {
            Token::BAnd => {
                self.consume(); // '&'
                Some(Type::Ref(Box::new(self.try_parse_type()?)))
            }
            // A tuple type like `(String, int32)`
            Token::LParen => {
                self.consume(); // '('
                let mut items = Vec::new();
                // `()`, the tuple of no values
                if matches!(self.peek().0, Token::RParen) {
                    self.consume();
                    return Some(Type::Tuple(items));
                }
                loop {
                    items.push(self.try_parse_type()?);
                    match self.next_token().0 {
                        Token::Comma => {}
                        Token::RParen => break,
                        _ => return None,
                    }
                }
                Some(Type::Tuple(items))
            }
            // A function type like `func(int32) -> bool`
            Token::Func => {
                self.consume(); // 'func'
                if !matches!(self.next_token().0, Token::LParen) {
                    return None;
                }
                let mut params = Vec::new();
                if matches!(self.peek().0, Token::RParen) {
                    self.consume();
                } else {
                    loop {
                        params.push(self.try_parse_type()?);
                        match self.next_token().0 {
                            Token::Comma => {}
                            Token::RParen => break,
                            _ => return None,
                        }
                    }
                }
                let ret = if matches!(self.peek().0, Token::Arrow) {
                    self.consume(); // '->'
                    self.try_parse_type()?
                } else {
                    Type::Void
                };
                Some(Type::Function { params, ret: Box::new(ret) })
            }
            Token::Identifier(mut name) => {
                self.consume();
                // A type of a module, like `env::Args`, as in `parse_type`
                if matches!(self.peek().0, Token::ColonColon) {
                    self.consume(); // '::'
                    let (Token::Identifier(item), _) = self.next_token() else { return None };
                    name = format!("{}::{}", name, item);
                }
                if self.type_params.contains(&name) {
                    return Some(Type::Param(name));
                }
                if !matches!(self.peek().0, Token::Lt) {
                    return Some(Type::Class(name));
                }

                // A generic class or enum with type arguments, like `Box<int32>`
                self.consume(); // '<'
                let mut args = Vec::new();
                loop {
                    args.push(self.try_parse_type()?);
                    match self.peek().0 {
                        Token::Comma => self.consume(),
                        Token::Gt => break,
                        _ => return None,
                    }
                }
                self.consume(); // '>'
                Some(Type::Generic { name, args })
            }
            tok if tok.is_type_keyword() => {
                self.consume();
                Some(tok.to_type())
            }
            _ => None,
        }
    }

    /// Tries to parse explicit type arguments `<int64, String>` after a name, starting at `<`.
    ///
    /// They only count as type arguments if everything between `<` and `>` is
    /// a type and the `>` is followed by `(` of a call, `{` of a brace
    /// initializer or `::` of an enum variant. Otherwise the lexer goes back to
    /// the `<`, so it can be read as something else, like a comparison.
    fn try_parse_type_args(&mut self) -> Option<Vec<Type>> {
        let checkpoint = self.lexer.checkpoint();
        let type_args = self.parse_type_args_or_none();
        if type_args.is_none() {
            self.lexer.rewind(checkpoint);
        }
        type_args
    }

    /// The part of [`Parser::try_parse_type_args`] that may give up halfway.
    fn parse_type_args_or_none(&mut self) -> Option<Vec<Type>> {
        self.consume(); // '<'
        let mut type_args = Vec::new();
        loop {
            type_args.push(self.try_parse_type()?);
            match self.peek().0 {
                Token::Comma => self.consume(),
                Token::Gt => break,
                _ => return None,
            }
        }
        self.consume(); // '>'

        let followed_by_use = match self.peek().0 {
            Token::LParen | Token::ColonColon => true,
            Token::LBrace => self.allow_brace_init,
            _ => false,
        };
        followed_by_use.then_some(type_args)
    }

    /// Parses a constructor of class `type_name`. `Constructor` is already consumed.
    ///
    /// ```text
    /// Constructor(params) { ... }
    /// Constructor(params);
    /// ```
    ///
    /// Without a body the constructor ends with `;`.
    ///
    /// # Panics
    ///
    /// Panics if the constructor contains a syntax error.
    fn parse_constructor(&mut self, type_name: &String) -> DeclarationKind {
        let params = self.parse_params(Some(type_name));
        let return_type = self.parse_return_type();
        let body = if matches!(self.peek().0, Token::LBrace) {
            Some(self.parse_body())
        } else {
            self.expect(Token::Semicolon, "after constructor declaration without body");
            None
        };

        DeclarationKind::Function {
            name: type_name.to_string(),
            type_params: vec![],
            params,
            body,
            return_type,
            parent: None,
            mangled: None,
            visibility: Visibility::Public,
            external: None,
        }
    }

    /// Parses a comma separated parameter list `( ... )`.
    ///
    /// `parent` is the name of the class when parsing a method, which gives
    /// `self` its type.
    ///
    /// # Panics
    ///
    /// Panics if a parameter contains a syntax error or the list isn't closed.
    fn parse_params(&mut self, parent: Option<&str>) -> Vec<Param> {
        self.expect(Token::LParen, "at start of parameter list");
        let mut params: Vec<Param> = Vec::new();

        while !matches!(self.peek_or_eof("while parsing parameters"), (Token::RParen, _)) {
            params.push(self.parse_param(parent));
            if !matches!(self.peek_or_eof("after parameter"), (Token::RParen, _)) {
                self.expect(Token::Comma, "between parameters");
            }
        }
        self.expect(Token::RParen, "at end of parameter list");
        params
    }

    /// Parses a single parameter `name: Type` with an optional `= default` value.
    ///
    /// Accepts a leading `mut` and `&`. A parameter named `self` takes no type
    /// annotation and gets the type of the `parent` class.
    ///
    /// # Panics
    ///
    /// Panics if the name isn't an identifier, the type is missing, or `self`
    /// is used outside of a class.
    fn parse_param(&mut self, parent: Option<&str>) -> Param {
        let mut mutable = false;
        if matches!(self.peek().0, Token::Mut) {
            self.consume();
            mutable = true;
        }

        if matches!(self.peek().0, Token::BAnd) {
            self.consume();
        }

        let first_param = self.next_expression();
        let name = match first_param.kind {
            ExprKind::Identifier(name) => name.to_string(),
            _ => ParseError::ParamTypeNotAllowed { span: first_param.span }.throw(&self.lexer.source)
        };
        if name == "self" {
            let class_name = parent
                .unwrap_or_else(|| diagnostic::throw("'self' parameter outside of a class method", Some(first_param.span.clone()), &self.lexer.source))
                .to_string();
            return Param {
                name,
                ty: Type::Class(class_name),
                ty_span: first_param.span,
                value: None,
                mutable,
                refine: None,
                only_called: false,
            };
        }


        self.expect(Token::Colon, "after parameter name");
        let (ty, ty_span) = self.parse_type();
        let refine = self.parse_refine();

        let mut default_value = None;
        if matches!(self.peek().0, Token::Assign) {
            let (_, span) = self.next_token(); // '='
            if refine.is_some() {
                diagnostic::throw("a parameter with `is` can't have a default value, the caller has to pass a checked one",
                    Some(span), &self.lexer.source);
            }
            default_value = Some(Box::new(self.next_expression()));
        }

        Param {
            name: name.to_string(),
            ty,
            ty_span,
            value: default_value,
            mutable,
            refine,
            only_called: false,
        }
    }

    /// Parses the variant a parameter has to be after its type, like
    /// `is FunctionCall` in `expr: &Expression is FunctionCall`, with the field
    /// before it if written, like `.kind` in `Expression.kind is FunctionCall`.
    ///
    /// # Panics
    ///
    /// Panics if a field isn't followed by `is`, or `is` not by a variant.
    fn parse_refine(&mut self) -> Option<Refine> {
        let field = if matches!(self.peek().0, Token::Dot) {
            self.consume(); // '.'
            let ExprKind::Identifier(field) = self.next_identifier("as field of the parameter's type").kind else { unreachable!() };
            if !matches!(self.peek().0, Token::Is) {
                diagnostic::throw(format!("expected `is` and a variant after '.{}', like `.{} is Variant`", field, field),
                    Some(self.peek().1), &self.lexer.source);
            }
            Some(field)
        } else {
            None
        };
        if !matches!(self.peek().0, Token::Is) {
            return None;
        }
        self.consume(); // 'is'
        let first = self.next_identifier("as variant after 'is'");
        let span = first.span.clone();
        let ExprKind::Identifier(first) = first.kind else { unreachable!() };
        // `is ExprKind::FunctionCall` names the enum too
        let (enum_name, variant) = if matches!(self.peek().0, Token::ColonColon) {
            self.consume(); // '::'
            let ExprKind::Identifier(variant) = self.next_identifier("as variant after '::'").kind else { unreachable!() };
            (Some(first), variant)
        } else {
            (None, first)
        };
        Some(Refine { field, enum_name, variant, span, inserted: false })
    }


    /// Parses an enum declaration `enum Name { ... }`. `enum` is already consumed.
    ///
    /// # Panics
    ///
    /// Panics if the declaration contains a syntax error.
    fn parse_enum_declaration(&mut self) -> DeclarationKind {
        let (name, _) = self.expect(Token::Identifier(String::new()), "in enum declaration");
        let name = name.to_string();
        let type_params = self.parse_optional_type_params();

        let outer_type_params = self.enter_type_params(&type_params);
        let (fields, field_names, methods) = self.parse_enum_body(&name);
        self.type_params = outer_type_params;

        DeclarationKind::Enum { name, type_params, fields, field_names, methods }
    }

    /// Parses an enum body: `Variant => Type` or plain `Variant` entries
    /// separated by commas, then its methods, optionally after a `;`.
    ///
    /// ```text
    /// enum Option<T> {
    ///   Some => T,
    ///   None;
    ///
    ///   pub func is_some(&self) -> bool { ... }
    /// }
    /// ```
    ///
    /// Returns each variant's name, index, payload type and the type's span,
    /// the names of the variants with named fields, and the methods. A variant
    /// without payload has the payload type [`Type::Void`] and the span of its
    /// name. One with named fields, `Binary => { lhs: Expr, rhs: Expr }`, has
    /// the tuple of their types, or the one field's type. Indices are assigned
    /// in declaration order, starting at 0.
    ///
    /// # Panics
    ///
    /// Panics if a variant or method contains a syntax error or the body isn't closed.
    #[allow(clippy::type_complexity)]
    fn parse_enum_body(&mut self, enum_name: &str) -> (Vec<(String, u32, Type, Span)>, Vec<(String, Vec<String>)>, Vec<Declaration>) {
        self.expect(Token::LBrace, "enum body");
        let mut index: u32 = 0;
        let mut fields: Vec<(String, u32, Type, Span)> = Vec::new();
        let mut field_names: Vec<(String, Vec<String>)> = Vec::new();
        let mut methods: Vec<Declaration> = Vec::new();
        while !matches!(self.peek_or_eof("enum body"), (Token::RBrace, _)) {
            // Methods come after the variants
            if matches!(self.peek().0, Token::Pub | Token::Func) {
                let mut visibility = Visibility::Private;
                if matches!(self.peek().0, Token::Pub) {
                    self.consume();
                    visibility = Visibility::Public;
                }
                let (_, func_span) = self.expect(Token::Func, "for an enum method");
                let method = self.parse_function_declaration(Some(enum_name.to_string()), visibility);
                methods.push(Declaration::new(method, func_span, Visibility::Private));
                continue;
            }
            if !methods.is_empty() {
                let (got, span) = self.peek();
                ParseError::UnexpectedToken { expected: Token::Func, got, span, context: "in enum body, variants come before the methods" }
                    .throw(&self.lexer.source);
            }

            let (name, name_span) = self.expect(Token::Identifier("enum name".to_string()), "in enum body");
            // A variant keeps its name, like `Name` in an enum of a module with a class `Name`
            let name = Token::Identifier(self.written(&name.to_string()));
            let (ty, ty_span) = match self.peek_or_eof("in enum body") {
                (Token::ThickArrow, _) => {
                    self.consume();
                    if matches!(self.peek().0, Token::LBrace) {
                        // `Binary => { lhs: Expr, op: Token, rhs: Expr }`
                        let (_, brace_span) = self.next_token();
                        let mut names: Vec<String> = Vec::new();
                        let mut types = Vec::new();
                        while !matches!(self.peek_or_eof("in variant fields").0, Token::RBrace) {
                            let (field, field_span) = self.expect(Token::Identifier("field".to_string()), "in variant fields");
                            let field = self.written(&field.to_string());
                            if names.contains(&field) {
                                diagnostic::throw(format!("the field '{}' is declared twice", field), Some(field_span), &self.lexer.source);
                            }
                            self.expect(Token::Colon, "after the field's name");
                            types.push(self.parse_type().0);
                            names.push(field);
                            if !matches!(self.peek_or_eof("in variant fields").0, Token::RBrace) {
                                self.expect(Token::Comma, "between variant fields");
                            }
                        }
                        let (_, close) = self.expect(Token::RBrace, "after variant fields");
                        if names.is_empty() {
                            diagnostic::throw("a variant with `{ }` needs at least one field, leave the `=> { }` out for none", Some(close), &self.lexer.source);
                        }
                        field_names.push((name.to_string(), names));
                        let ty = if types.len() == 1 { types.remove(0) } else { Type::Tuple(types) };
                        (ty, brace_span)
                    } else {
                        self.parse_type()
                    }
                }
                (Token::Comma | Token::Semicolon | Token::RBrace | Token::Pub | Token::Func, _) => (Type::Void, name_span),
                (got, span) => ParseError::UnexpectedToken {
                    expected: Token::ThickArrow,
                    got,
                    span,
                    context: "or ',' after enum variant",
                }.throw(&self.lexer.source),
            };
            fields.push((name.to_string(), index, ty, ty_span));
            index += 1;

            if matches!(self.peek_or_eof(", or }"), (Token::Comma | Token::Semicolon, _)) {
                self.consume();
            }
        }
        self.expect(Token::RBrace, "enum body");

        (fields, field_names, methods)
    }

    // --- Variable Parsing ---

    /// Parses a variable declaration. `let` or `mut` is already consumed.
    ///
    /// ```text
    /// let name: Type = value;
    /// mut name = value;
    /// let name: Class = { field: value };
    /// ```
    ///
    /// # Panics
    ///
    /// Panics if the declaration contains a syntax error, or if a brace
    /// initializer is used without a type annotation.
    fn parse_variable(&mut self, mutable: bool) -> StmtKind {
        // `let (a, b) = value;` takes the values out of a tuple
        if matches!(self.peek().0, Token::LParen) {
            self.consume(); // '('
            let mut names = Vec::new();
            while !matches!(self.peek_or_eof("in tuple of variables").0, Token::RParen) {
                let (name, _) = self.expect(Token::Identifier(String::new()), "in tuple of variables");
                names.push(self.written(&name.to_string()));
                if !matches!(self.peek_or_eof("in tuple of variables").0, Token::RParen) {
                    self.expect(Token::Comma, "between variables");
                }
            }
            self.expect(Token::RParen, "at end of tuple of variables");
            self.expect(Token::Assign, "after tuple of variables");
            let value = self.next_expression();
            self.expect(Token::Semicolon, "after variable declaration");
            return StmtKind::Destructure { names, value, mutable };
        }
        let (name, _) = self.expect(Token::Identifier(String::new()), "in variable declaration");
        let typedef = if matches!(self.peek_or_eof("at instantiation"), (Token::Colon, _)) {
            self.consume();
            let typedef = self.parse_type();
            Some(typedef.0)
        } else { None };

        self.expect(Token::Assign, "after type in variable declaration");

        // `{ x: 1 }` initializes a class, `{1, 2}` is an array literal. An empty
        // `{}` initializes a class only if the type says it's one.
        let is_array = matches!(typedef, Some(Type::Array(..)));
        let value = match self.peek() {
            (Token::LBrace, span) if !is_array && self.brace_init_ahead(typedef.is_some()) => {
                self.consume(); // consume '{'
                // `let b: Box<int32> = { ... }` passes the type arguments on
                let (class, type_args) = match &typedef {
                    Some(Type::Generic { name, args }) => (name.clone(), args.clone()),
                    other => {
                        let class = other.as_ref().and_then(Type::class_name).unwrap_or_else(|| diagnostic::throw(
                            "a brace initializer needs a class type annotation, like `let p: Point = { ... }`",
                            Some(span.clone()),
                            &self.lexer.source,
                        ));
                        (class, vec![])
                    }
                };
                let kind = self.parse_brace_inst(class, type_args);
                Expr::new(kind, span)
            }
            _ => self.next_expression(),
        };
        self.expect(Token::Semicolon, "after variable declaration");

        StmtKind::Instantiation {
            name: self.written(&name.to_string()),
            typedef,
            value,
            mutable
        }
    }

    /// Whether the `{` coming next starts a class brace initializer like
    /// `{ x: 1 }`, rather than an array literal like `{1, 2}`. An empty `{}`
    /// counts as one if `empty_is_init`.
    fn brace_init_ahead(&mut self, empty_is_init: bool) -> bool {
        let checkpoint = self.lexer.checkpoint();
        self.consume(); // '{'
        let first = self.lexer.get_next_token().map(|(t, _)| t);
        let second = self.lexer.get_next_token().map(|(t, _)| t);
        self.lexer.rewind(checkpoint);
        match (first, second) {
            (Ok(Token::RBrace), _) => empty_is_init,
            (Ok(Token::Identifier(_)), Ok(Token::Colon)) => true,
            _ => false,
        }
    }

    /// Parses an array literal `{a, b, c}`, the `{` is already consumed.
    ///
    /// # Panics
    ///
    /// Panics if a value is invalid or the literal isn't closed.
    fn parse_array_literal(&mut self) -> ExprKind {
        let mut values = Vec::new();
        while !matches!(self.peek_or_eof("in array literal"), (Token::RBrace, _)) {
            values.push(self.next_expression());
            if !matches!(self.peek_or_eof("in array literal"), (Token::RBrace, _)) {
                self.expect(Token::Comma, "between array values");
            }
        }
        self.consume(); // '}'
        ExprKind::ArrayLiteral(values)
    }

    /// Parses the fields of a brace initializer `{ field: value, ... }` for `class`,
    /// with the explicit `type_args` of a generic class.
    ///
    /// The opening `{` is already consumed.
    ///
    /// # Panics
    ///
    /// Panics if a field contains a syntax error or the initializer isn't closed.
    fn parse_brace_inst(&mut self, class: String, type_args: Vec<Type>) -> ExprKind {
        let mut fields: Vec<(String, Expr)> = Vec::new();

        while !matches!(self.peek_or_eof("in struct initializer"), (Token::RBrace, _)) {
            let (name_tok, _) = self.expect(
                Token::Identifier(String::new()),
                "as field name in struct initializer",
            );
            self.expect(Token::Colon, "after field name in struct initializer");
            let value = self.next_expression();
            fields.push((self.written(&name_tok.to_string()), value));

            if !matches!(self.peek_or_eof("after struct field"), (Token::RBrace, _)) {
                self.expect(Token::Comma, "between struct fields");
            }
        }
        self.consume(); // consume '}'

        ExprKind::StructInit { class, type_args, fields }
    }

    /// Parses an expression statement `expr;`, starting with the already consumed
    /// `cur_token`.
    ///
    /// # Panics
    ///
    /// Panics if the expression is invalid or isn't followed by `;`.
    fn parse_expr_stmt(&mut self, cur_token: Token, span: Span) -> StmtKind {
        let expr = self.parse_expression(cur_token, span);
        if matches!(self.peek().0, Token::Bind) {
            return self.parse_bind(expr);
        }
        self.expect(Token::Semicolon, "after expression statement");
        StmtKind::Expression(expr)
    }

    /// Parses the rest of `value bind Pattern(x) ?? leave;` after the already
    /// parsed `value`, with `bind` next. What follows `??` is `return`,
    /// `break`, `continue` or an expression like `panic("...")`, sema checks
    /// that it leaves.
    ///
    /// # Panics
    ///
    /// Panics if the pattern is invalid or the statement isn't closed with `;`.
    fn parse_bind(&mut self, value: Expr) -> StmtKind {
        self.consume(); // consume 'bind'
        let (pattern, _) = self.parse_pattern();
        let otherwise = if matches!(self.peek().0, Token::QuestionQuestion) {
            self.consume();
            let (cur, span) = self.next_token();
            let leave = match cur {
                Token::Return => StmtKind::Return(self.parse_return_value()),
                Token::Break => StmtKind::Break,
                Token::Continue => StmtKind::Continue,
                other => StmtKind::Expression(self.parse_expression(other, span.clone())),
            };
            Some(Block { stmts: vec![Stmt::new(leave, span, Type::Unknown)], value: None })
        } else {
            None
        };
        self.expect(Token::Semicolon, "after 'bind'");
        StmtKind::Bind { value, pattern, otherwise }
    }

    // --- Expression Parsing ---

    /// Parses an expression starting with the already consumed `cur` token.
    ///
    /// `*` and `/` bind tighter than `+` and `-`, and operators of the same
    /// precedence are left associative, so `a - b * c - d` parses as
    /// `(a - (b * c)) - d`.
    ///
    /// # Panics
    ///
    /// Panics if `cur` can't start an expression.
    fn parse_expression(&mut self, cur: Token, span: Span) -> Expr {
        let lhs = self.parse_operand(cur, span);
        let condition = self.parse_binary(lhs, 0);
        // `condition ? a : b` binds loosest of all and from the right, so
        // `x > 0 ? 1 : y > 0 ? 2 : 3` is `x > 0 ? 1 : (y > 0 ? 2 : 3)`
        if !matches!(self.peek().0, Token::Question) {
            return condition;
        }
        self.consume(); // '?'
        let then_value = self.next_expression();
        self.expect(Token::Colon, "between the two values of `? :`");
        let else_value = self.next_expression();
        let span = condition.span.clone();
        Expr::new(ExprKind::Ternary {
            condition: Box::new(condition),
            then_value: Box::new(then_value),
            else_value: Box::new(else_value),
        }, span)
    }

    /// Parses an operand of a binary operator starting with the already
    /// consumed `cur` token: a primary followed by any number of `as` conversions.
    ///
    /// `as` binds tighter than binary operators but looser than `-`, so
    /// `-x as uint8 * 2` parses as `((-x) as uint8) * 2`.
    ///
    /// # Panics
    ///
    /// Panics if `cur` can't start an expression.
    fn parse_operand(&mut self, cur: Token, span: Span) -> Expr {
        let mut expr = self.parse_primary(cur, span);
        while matches!(self.peek().0, Token::As) {
            expr = self.parse_conversion(expr);
        }
        expr
    }

    /// Parses the binary operators following the already parsed `lhs`, using
    /// precedence climbing.
    ///
    /// Only operators with a precedence of at least `min_precedence` are
    /// consumed, the rest is left for the caller.
    ///
    /// # Panics
    ///
    /// Panics if an operator isn't followed by an operand.
    fn parse_binary(&mut self, mut lhs: Expr, min_precedence: u8) -> Expr {
        while let Some(precedence) = binary_precedence(&self.peek().0) {
            if precedence < min_precedence {
                break;
            }
            // `value is pattern` has a pattern on its right, no expression.
            // `value is not pattern` is `!(value is pattern)`
            if matches!(self.peek().0, Token::Is) {
                self.consume();
                let negated = matches!(self.peek().0, Token::Not);
                if negated {
                    self.consume();
                }
                let (pattern, _) = self.parse_pattern();
                let span = lhs.span.clone();
                lhs = Expr::new(ExprKind::Is { value: Box::new(lhs), pattern: Box::new(pattern) }, span.clone());
                if negated {
                    lhs = Expr::new(ExprKind::Not(Box::new(lhs)), span);
                }
                continue;
            }
            let (op, _) = self.next_token();
            let (cur, rhs_span) = self.next_token();
            // `value ?? return x`, `?? break` or `?? continue` leave instead of giving a default
            if op == Token::QuestionQuestion && matches!(cur, Token::Return | Token::Break | Token::Continue) {
                let kind = match cur {
                    Token::Return => StmtKind::Return(self.parse_return_value()),
                    Token::Break => StmtKind::Break,
                    _ => StmtKind::Continue,
                };
                let leave = Stmt::new(kind, rhs_span.clone(), Type::Unknown);
                let rhs = Expr::new(ExprKind::Leave(Box::new(leave)), rhs_span);
                let span = lhs.span.clone();
                lhs = Expr::new(ExprKind::BinaryExpr { lhs: Box::new(lhs), op, rhs: Box::new(rhs) }, span);
                continue;
            }
            let mut rhs = self.parse_operand(cur, rhs_span);

            // Operators that bind tighter than `op` belong to its right side, and
            // another `??` too, so `a ?? b ?? c` is `a ?? (b ?? c)`
            while let Some(next_precedence) = binary_precedence(&self.peek().0) {
                let right_to_left = op == Token::QuestionQuestion && self.peek().0 == Token::QuestionQuestion;
                if next_precedence < precedence || (next_precedence == precedence && !right_to_left) {
                    break;
                }
                rhs = self.parse_binary(rhs, next_precedence);
            }

            let span = lhs.span.clone();
            lhs = Expr::new(ExprKind::BinaryExpr { lhs: Box::new(lhs), op, rhs: Box::new(rhs) }, span);
        }
        lhs
    }

    /// Parses a single operand starting with the already consumed `cur` token,
    /// without any binary operator following it.
    ///
    /// # Panics
    ///
    /// Panics if `cur` can't start an expression.
    fn parse_primary(&mut self, cur: Token, span: Span) -> Expr {
        let kind = match cur {
            Token::Minus            => return self.parse_negation(span),
            // `!` applies to the operand right after it, so `!a && b` is `(!a) && b`
            Token::Bang => {
                let (cur, operand_span) = self.next_token();
                let operand = self.parse_primary(cur, operand_span);
                return Expr::new(ExprKind::Not(Box::new(operand)), span);
            }
            Token::CharLiteral(value) => ExprKind::CharLiteral(value),
            // A `{` after `if`, `while` or `match` opens the body instead
            Token::LBrace if self.allow_brace_init => self.parse_array_literal(),
            // `[a, b]`, an array or a `Vector`, whichever is expected
            Token::LBracket => {
                let prev_brace = self.allow_brace_init;
                self.allow_brace_init = true;
                let mut values = Vec::new();
                while !matches!(self.peek_or_eof("in list").0, Token::RBracket) {
                    values.push(self.next_expression());
                    if !matches!(self.peek_or_eof("in list").0, Token::RBracket) {
                        self.expect(Token::Comma, "between list values");
                    }
                }
                self.consume(); // ']'
                self.allow_brace_init = prev_brace;
                ExprKind::ArrayLiteral(values)
            }
            // Parentheses group, like `(a + b) * c`, with commas they make a tuple like `(a, b)`
            Token::LParen => {
                // `(x) => x * 2`, a lambda
                if self.lambda_ahead() {
                    return self.parse_lambda(span);
                }
                // `()`, the tuple of no values, like in `Ok(())`
                if matches!(self.peek().0, Token::RParen) {
                    self.consume();
                    return self.parse_postfix(Expr::new(ExprKind::Tuple(Vec::new()), span));
                }
                let prev_brace = self.allow_brace_init;
                self.allow_brace_init = true;
                let inner = self.next_expression();
                if matches!(self.peek().0, Token::Comma) {
                    let mut values = vec![inner];
                    while matches!(self.peek().0, Token::Comma) {
                        self.consume();
                        if matches!(self.peek().0, Token::RParen) {
                            break;
                        }
                        values.push(self.next_expression());
                    }
                    self.allow_brace_init = prev_brace;
                    self.expect(Token::RParen, "at end of tuple");
                    return self.parse_postfix(Expr::new(ExprKind::Tuple(values), span));
                }
                self.allow_brace_init = prev_brace;
                self.expect(Token::RParen, "after expression in parentheses");
                return self.parse_postfix(inner);
            }
            Token::False            => ExprKind::Boolean(false),
            Token::Print            => self.parse_print(),
            Token::IntLiteral(value)   => ExprKind::IntLiteral(value),
            Token::FloatLiteral(value) => ExprKind::FloatLiteral(value),
            Token::Identifier(name) => self.parse_identifier(name, span.clone()),
            // `String(bytes, length)`, the constructor of the prelude's class
            Token::StringTy if matches!(self.peek().0, Token::LParen) => self.parse_function_call("String".to_string(), None, vec![]),
            // The limits of an integer type, like `int32::MAX`
            int @ (Token::Int8Ty | Token::Int16Ty | Token::Int32Ty | Token::Int64Ty
                | Token::UInt8Ty | Token::UInt16Ty | Token::UInt32Ty | Token::UInt64Ty)
                if matches!(self.peek().0, Token::ColonColon) => self.parse_colon_access(int.to_string(), vec![]),
            Token::True             => ExprKind::Boolean(true),
            Token::BAnd             => self.parse_refrence(),
            Token::SelfRef          => self.parse_identifier("self".to_string(), span.clone()),
            Token::StringLiteral(literal) => ExprKind::StringLiteral(literal),
            Token::Match  => self.parse_match(),
            Token::If     => self.parse_if(),
            other => diagnostic::throw(format!("'{}' is not a valid expression", other), Some(span), &self.lexer.source),
        };
        self.parse_postfix(Expr::new(kind, span))
    }

    /// Consumes the next token and parses the expression it starts.
    ///
    /// # Panics
    ///
    /// Panics if the next token can't start an expression.
    fn next_expression(&mut self) -> Expr {
        let (cur, span) = self.next_token();
        self.parse_expression(cur, span)
    }

    /// Parses a negation `-operand`. `-` is already consumed, `span` is its position.
    ///
    /// Only the operand right after `-` is negated, so `-x + 1` is `(-x) + 1`.
    ///
    /// # Panics
    ///
    /// Panics if `-` isn't followed by an expression.
    fn parse_negation(&mut self, span: Span) -> Expr {
        let (cur, operand_span) = self.next_token();
        let operand = self.parse_primary(cur, operand_span);
        let mut negated = -operand;
        negated.span = span;
        negated
    }

    /// Parses a print call `print(expr)`. `print` is already consumed.
    ///
    /// # Panics
    ///
    /// Panics if the argument isn't wrapped in parentheses.
    fn parse_print(&mut self) -> ExprKind {
        self.expect(Token::LParen, "after 'print'");
        let value = self.next_expression();
        self.expect(Token::RParen, "after print argument");
        ExprKind::Print(Box::new(value))
    }

    /// Parses whatever follows an already consumed identifier.
    ///
    /// Depending on the next token this becomes a `::` access, a brace
    /// initializer, a function call, an assignment or just the identifier
    /// itself. Field accesses and method calls with `.` are parsed afterwards,
    /// see [`Parser::parse_postfix`].
    ///
    /// # Panics
    ///
    /// Panics if the following construct contains a syntax error.
    fn parse_identifier(&mut self, identifier: String, span: Span) -> ExprKind {
        // Explicit type arguments, like `max<int64>(3, 7)`, `Box<int32> { ... }` or `Option<int32>::Some(5)`
        if matches!(self.peek().0, Token::Lt) {
            if let Some(type_args) = self.try_parse_type_args() {
                return match self.peek().0 {
                    Token::LBrace => {
                        self.consume(); // '{'
                        self.parse_brace_inst(identifier, type_args)
                    }
                    Token::ColonColon => self.parse_colon_access(identifier, type_args),
                    _ => self.parse_function_call(identifier, None, type_args),
                };
            }
        }

        match self.peek().0 {
            Token::ColonColon => self.parse_colon_access(identifier, vec![]),
            Token::LBrace if self.allow_brace_init => {
                self.consume();
                return self.parse_brace_inst(identifier, vec![]);
            }
            Token::LParen => self.parse_function_call(identifier, None, vec![]),
            // A plain name is a variable, parameter or field, which keeps its written name
            Token::Assign => self.parse_assignment(Expr::new(ExprKind::Identifier(self.written(&identifier)), span)),
            token if token.compound_operator().is_some() => self.parse_assignment(Expr::new(ExprKind::Identifier(self.written(&identifier)), span)),
            _             => ExprKind::Identifier(self.written(&identifier)),
        }
    }

    /// Parses a `::` access on `name`.
    ///
    /// ```text
    /// Color::Red
    /// Shape::Circle(value)
    /// Shape::Rect { w: 1, h: 2 }
    /// ```
    ///
    /// With a payload this becomes an [`ExprKind::EnumInit`], otherwise an
    /// [`ExprKind::ColonAccess`]. A call of a module's function like
    /// `fs::read(path)` looks like a payload too, sema tells them apart.
    /// With no or several arguments, like `fs::write(path, text)`, it can
    /// only be a call, a [`ExprKind::FunctionCall`] of `fs::write`.
    ///
    /// # Panics
    ///
    /// Panics if `::` isn't followed by an identifier or the payload is invalid.
    fn parse_colon_access(&mut self, name: String, type_args: Vec<Type>) -> ExprKind {
        self.expect(Token::ColonColon, "in colon access");
        let (mut tag, _span) = self.expect(Token::Identifier("tag".to_string()), "at tag");
        // With the module in front, like `shapes::Kind::Round` or `shapes::Point::origin()`:
        // the last name is the variant or function, the ones before it the type
        let mut name = name;
        while matches!(self.peek().0, Token::ColonColon) {
            self.consume();
            name = format!("{}::{}", name, tag);
            tag = self.expect(Token::Identifier("tag".to_string()), "at tag").0;
        }

        if matches!(self.peek_or_eof("enum tag construction"), (Token::LParen, _)){
            let qualified = format!("{}::{}", name, tag);
            let ExprKind::FunctionCall { mut params, type_args: _, .. } = self.parse_function_call(qualified.clone(), None, vec![]) else {
                unreachable!("parse_function_call gives a call");
            };
            if params.len() == 1 {
                return ExprKind::EnumInit { name, type_args, tag: tag.to_string(), value: Box::new(params.remove(0)) };
            }
            return ExprKind::FunctionCall { name: qualified, type_args, params, receiver: None, mangled: None };
        }

        // Unless the `{` opens a body, like in `match Light::Red { ... }`
        if let (Token::LBrace, brace_span) = self.peek_or_eof("enum tag construction") && self.allow_brace_init {
            self.consume(); // consume '{'
            // Placeholder class name — sema replaces it with the variant's payload type.
            let inner_kind = self.parse_brace_inst(name.clone(), vec![]);
            let inner_expr = Expr::new(inner_kind, brace_span);
            return ExprKind::EnumInit { name, type_args, tag: tag.to_string(), value: Box::new(inner_expr) };
        }

        ExprKind::ColonAccess { name, type_args, tag: tag.to_string() }
    }

    /// Parses the argument list of a call to `name`, starting at `(`.
    ///
    /// `receiver` is the object for method calls like `obj.method()`,
    /// `type_args` the explicit type arguments of a generic call.
    ///
    /// # Panics
    ///
    /// Panics if an argument is invalid or the list isn't closed.
    fn parse_function_call(&mut self, name: String, receiver: Option<Box<Expr>>, type_args: Vec<Type>) -> ExprKind {
        self.consume(); // consume '('

        let mut params: Vec<Expr> = Vec::new();
        while !matches!(self.peek_or_eof("while parsing function call arguments"), (Token::RParen, _)) {
            params.push(self.next_expression());
            if !matches!(self.peek_or_eof("after function call argument"), (Token::RParen, _)) {
                self.expect(Token::Comma, "between function call arguments");
            }
        }
        self.consume(); // consume ')'
        ExprKind::FunctionCall { name, type_args, params, receiver, mangled: None }
    }

    /// Parses the accesses following the already parsed `expr`, like `.field`,
    /// `.method(...)`, `.method<T>(...)` or `[index]`, in any combination such
    /// as `self.data.get(i).x` or `grid[1][2]`.
    ///
    /// A field access or index followed by `=` becomes an assignment like
    /// `a.b = value` or `a[i] = value`.
    ///
    /// # Panics
    ///
    /// Panics if a `.` isn't followed by a name.
    fn parse_postfix(&mut self, mut expr: Expr) -> Expr {
        while matches!(self.peek().0, Token::Dot | Token::LBracket) {
            if let (Token::LBracket, span) = self.next_token() {
                // Inside the brackets a `{` is an array literal again, even after `if`
                let prev_brace = self.allow_brace_init;
                self.allow_brace_init = true;
                let index = self.next_expression();
                self.allow_brace_init = prev_brace;
                self.expect(Token::RBracket, "after index");
                expr = Expr::new(ExprKind::Index { object: Box::new(expr), index: Box::new(index) }, span);
                continue;
            }
            // The access gets the position of the field or method name. A tuple's values are `.0`, `.1`, ...
            let (name, span) = match self.peek().0 {
                Token::IntLiteral(_) => self.next_token(),
                _ => self.expect(Token::Identifier(String::new()), "after '.'"),
            };
            let name = name.to_string();

            // A method call, possibly with explicit type arguments like `b.convert<float64>()`
            let type_args = if matches!(self.peek().0, Token::Lt) { self.try_parse_type_args() } else { None };
            expr = if type_args.is_some() || matches!(self.peek().0, Token::LParen) {
                let kind = self.parse_function_call(name, Some(Box::new(expr)), type_args.unwrap_or_default());
                Expr::new(kind, span)
            } else {
                Expr::new(ExprKind::FieldAccess { object: Box::new(expr), field: name }, span)
            };
        }

        let assigns = matches!(self.peek().0, Token::Assign) || self.peek().0.compound_operator().is_some();
        if matches!(expr.kind, ExprKind::FieldAccess { .. } | ExprKind::Index { .. }) && assigns {
            let span = expr.span.clone();
            expr = Expr::new(self.parse_assignment(expr), span);
        }
        expr
    }

    /// Parses an assignment to `lhs`, starting at `=` or a compound
    /// assignment like `+=`. `a += b` is `a = a + b`.
    ///
    /// # Panics
    ///
    /// Panics if the value is invalid.
    fn parse_assignment(&mut self, lhs: Expr) -> ExprKind {
        let (operator, span) = self.next_token();
        let mut rhs = self.next_expression();
        if let Some(op) = operator.compound_operator() {
            rhs = Expr::new(ExprKind::BinaryExpr { lhs: Box::new(lhs.clone()), op, rhs: Box::new(rhs) }, span);
        }
        ExprKind::Assignment { lhs: Box::new(lhs), rhs: Box::new(rhs) }
    }

    /// Parses a conversion `value as Type`, starting at `as`.
    ///
    /// # Panics
    ///
    /// Panics if `as` isn't followed by a type.
    fn parse_conversion(&mut self, value: Expr) -> Expr {
        self.consume(); // consume 'as'
        let (target, _) = self.parse_type();
        let span = value.span.clone();
        Expr::new(ExprKind::Convert { value: Box::new(value), target }, span)
    }

    /// Parses a reference `&expr`. `&` is already consumed.
    ///
    /// # Panics
    ///
    /// Panics if the referenced expression is invalid.
    fn parse_refrence(&mut self) -> ExprKind {
        // `&[a, b]` lends a list of values made right there to a function
        if matches!(self.peek().0, Token::LBracket) {
            self.consume(); // '['
            let mut values = Vec::new();
            while !matches!(self.peek_or_eof("in slice").0, Token::RBracket) {
                values.push(self.next_expression());
                if !matches!(self.peek_or_eof("in slice").0, Token::RBracket) {
                    self.expect(Token::Comma, "between slice values");
                }
            }
            self.expect(Token::RBracket, "at end of slice");
            return ExprKind::SliceLiteral(values);
        }
        let inner = self.next_expression();
        ExprKind::Ref(Box::new(inner))
    }
}

/// Turns every `impl Type { ... }` of the module `module` into a public trait
/// with the methods' signatures and an `impl` of it for `Type`, so the methods
/// exist wherever the module is imported.
///
/// The trait is named like `String@std::string`, which can't be written, so
/// nothing else refers to it. A generic block gets a generic trait. A second block for the same type in a module
/// gets `#2` and so on appended.
pub fn desugar_inherent_impls(stmts: &mut Vec<Stmt>, module: &str) {
    let mut seen: HashMap<String, usize> = HashMap::new();
    let mut i = 0;
    while i < stmts.len() {
        let StmtKind::Declaration(Declaration { kind: DeclarationKind::Impl { trait_name, trait_args, type_params, target, methods }, span, .. }) = &mut stmts[i].kind else {
            i += 1;
            continue;
        };
        if !trait_name.is_empty() {
            i += 1;
            continue;
        }

        let target_name = target.owner_name().unwrap_or_else(|| target.to_string());
        let count = seen.entry(target_name.clone()).or_insert(0);
        *count += 1;
        *trait_name = match *count {
            1 => format!("{}@{}", target_name, module),
            n => format!("{}@{}#{}", target_name, module, n),
        };
        let signatures = methods.iter().map(|method| {
            let mut kind = method.kind.clone();
            if let DeclarationKind::Function { body, parent, .. } = &mut kind {
                *body = None;
                *parent = Some(trait_name.clone());
            }
            Declaration::new(kind, method.span.clone(), method.visibility.clone())
        }).collect();
        // `impl<T> Vector<T> { ... }` becomes the generic trait `Vector@main<T>`,
        // implemented as `impl<T> Vector@main<T> for Vector<T>`
        *trait_args = type_params.iter().map(|p| Type::Param(p.name.clone())).collect();
        let span = span.clone();
        let declaration = Declaration::new(
            DeclarationKind::Trait { name: trait_name.clone(), type_params: type_params.clone(), methods: signatures },
            span.clone(),
            Visibility::Public,
        );
        stmts.insert(i, Stmt::new(StmtKind::Declaration(declaration), span, Type::Unknown));
        i += 2;
    }
}

/// Precedence of `token` as a binary operator, higher binds tighter.
/// `None` if it isn't a binary operator.
fn binary_precedence(token: &Token) -> Option<u8> {
    match token {
        Token::OrOr => Some(1),
        Token::AndAnd => Some(2),
        Token::EqEq | Token::NotEq | Token::Lt | Token::LtEq | Token::Gt | Token::GtEq | Token::Is => Some(3),
        // `count ?? 0 == 5` compares the value, `x ?? y + 1` adds to the default
        Token::QuestionQuestion => Some(4),
        // Like in Rust: `a == b ^ c` compares with `b ^ c`, `a ^ b + 1` adds first
        Token::Caret => Some(5),
        Token::Plus | Token::Minus       => Some(6),
        Token::Multiply | Token::Divide | Token::Percent => Some(7),
        _ => None,
    }
}
