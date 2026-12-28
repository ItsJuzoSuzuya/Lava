use std::fmt::Display;
use std::ops::Neg;

use inkwell::AddressSpace;
use inkwell::basic_block::BasicBlock;
use inkwell::intrinsics::Intrinsic;
use inkwell::module::Linkage;
use inkwell::types::{BasicType, BasicTypeEnum, FunctionType};
use inkwell::values::{BasicMetadataValueEnum, BasicValueEnum, FunctionValue, IntValue, PointerValue, StructValue};

use crate::codegen_ctx::{CodegenError, CodegenContext, function_symbol};
use crate::runtime;
use crate::sema::{CALL_VALUE, CLONE, COPY, GET, SLICE_LEN, TAKE, UNIQUE_TAKE, compares_contents, without_refs};
use crate::span::Span;
use crate::statement::{Stmt, bind_is_patterns, codegen_if, codegen_is, codegen_match};
use crate::sym::{OwnedSlot, Symbol};
use crate::token::Token;
use crate::traits::codegen::Codegen;
use crate::r#type::Type;


/// The prelude enum the variant `name` belongs to when written without it:
/// `Result` for `Ok` and `Err`, `Option` for `Some` and `None`.
pub fn prelude_variant_enum(name: &str) -> Option<&'static str> {
    match name {
        "Ok" | "Err" => Some("Result"),
        "Some" | "None" => Some("Option"),
        _ => None,
    }
}

#[derive(Debug, Clone)]
pub enum Pattern {
    /// `Shape::Circle(radius)`, `Some(Ok(x))` or `None`: a variant, and the
    /// pattern its payload has to match if it's given. `Rect(w, h)` matches a
    /// tuple payload, like `Rect((w, h))`.
    EnumVariant {
        enum_name: String,
        variant: String,
        payload: Option<Box<Pattern>>,
    },
    /// A literal like `5` or `"run"`, or a name that matches anything and
    /// binds it.
    Literal(Expr),
    Wildcard,
    /// `[first, second]`, `[first, ..rest]` or `[.., last]`: the items of a
    /// fixed array or a `Vector`, each matched by its own pattern.
    List {
        /// The patterns of the items before the `..`, all of them without one.
        before: Vec<Pattern>,
        /// The `..` standing for any number of items in between, if there's one.
        rest: Option<ListRest>,
        /// The patterns of the last items, after the `..`.
        after: Vec<Pattern>,
    },
    /// `(a, b)`: the values of a tuple, each matched by its own pattern.
    Tuple(Vec<Pattern>),
    /// `Op::Add | Op::Sub`: matches if any of the alternatives does. The
    /// alternatives can't bind names.
    Or(Vec<Pattern>),
    /// `mut errs`, a name whose value can be changed, like in `Err(mut errs)`.
    /// Sema checks the matched value may be changed and leaves the plain name.
    Mut(Box<Pattern>),
    /// `{ lhs, op: o, .. }`, the payload of a variant with named fields, like
    /// `ExprKind::Binary { lhs, .. }`. Sema turns it into the tuple pattern of
    /// the payload, in the order the fields are declared.
    Fields {
        /// Each named field and the pattern its value has to match. `lhs`
        /// alone binds the field to a variable of the same name.
        fields: Vec<(String, Pattern, Span)>,
        /// Whether `..` stands for the fields not named.
        rest: bool,
    },
}

/// The `..` or `..name` in a list pattern.
#[derive(Debug, Clone)]
pub struct ListRest {
    /// The name the items in between are bound to, as a smaller array or a
    /// `Vector` looking at them.
    pub binding: Option<String>,
    /// Position of the `..`.
    pub span: Span,
    /// Type of the binding, known after sema.
    pub ty: Type,
}

impl Pattern {
    /// The pattern `Some(name)`-style variants bind their payload with, a plain name.
    pub fn name(name: &str, span: Span) -> Pattern {
        Pattern::Literal(Expr::new(ExprKind::Identifier(name.to_string()), span))
    }

    /// Whether the pattern matches any value of its type no matter its shape:
    /// `_`, a name, or a tuple of those. List and variant patterns can fail.
    pub fn always_matches(&self) -> bool {
        match self {
            Pattern::Wildcard => true,
            Pattern::Literal(expr) => matches!(expr.kind, ExprKind::Identifier(_)),
            Pattern::Tuple(items) => items.iter().all(Pattern::always_matches),
            Pattern::Fields { fields, .. } => fields.iter().all(|(_, p, _)| p.always_matches()),
            Pattern::Or(alternatives) => alternatives.iter().any(Pattern::always_matches),
            Pattern::Mut(inner) => inner.always_matches(),
            Pattern::EnumVariant { .. } | Pattern::List { .. } => false,
        }
    }

    /// The names the pattern binds, like `token` of `Ok(token)` or `first`
    /// and `rest` of `[first, ..rest]`.
    pub fn names(&self) -> Vec<String> {
        match self {
            Pattern::Literal(Expr { kind: ExprKind::Identifier(name), .. }) => vec![name.clone()],
            Pattern::Literal(_) | Pattern::Wildcard => vec![],
            Pattern::EnumVariant { payload, .. } => payload.as_ref().map(|p| p.names()).unwrap_or_default(),
            Pattern::List { before, rest, after } => {
                let mut names: Vec<String> = before.iter().flat_map(Pattern::names).collect();
                names.extend(rest.iter().filter_map(|rest| rest.binding.clone()));
                names.extend(after.iter().flat_map(Pattern::names));
                names
            }
            Pattern::Tuple(items) => items.iter().flat_map(Pattern::names).collect(),
            Pattern::Fields { fields, .. } => fields.iter().flat_map(|(_, p, _)| p.names()).collect(),
            Pattern::Or(alternatives) => alternatives.iter().flat_map(Pattern::names).collect(),
            Pattern::Mut(inner) => inner.names(),
        }
    }
}

impl Display for Pattern {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Pattern::Literal(expr) => write!(f, "{}", expr.kind),
            Pattern::Wildcard => write!(f, "_"),
            Pattern::EnumVariant { enum_name, variant, payload } => match payload.as_deref() {
                // A tuple payload is written without its own parentheses
                Some(Pattern::Tuple(items)) => {
                    let items: Vec<String> = items.iter().map(|p| p.to_string()).collect();
                    write!(f, "{}::{}({})", enum_name, variant, items.join(", "))
                }
                Some(fields @ Pattern::Fields { .. }) => write!(f, "{}::{} {}", enum_name, variant, fields),
                Some(payload) => write!(f, "{}::{}({})", enum_name, variant, payload),
                None => write!(f, "{}::{}", enum_name, variant),
            },
            Pattern::List { before, rest, after } => {
                let mut items: Vec<String> = before.iter().map(|p| p.to_string()).collect();
                if let Some(rest) = rest {
                    items.push(format!("..{}", rest.binding.as_deref().unwrap_or("")));
                }
                items.extend(after.iter().map(|p| p.to_string()));
                write!(f, "[{}]", items.join(", "))
            }
            Pattern::Tuple(items) => {
                let items: Vec<String> = items.iter().map(|p| p.to_string()).collect();
                write!(f, "({})", items.join(", "))
            }
            Pattern::Or(alternatives) => {
                let items: Vec<String> = alternatives.iter().map(|p| p.to_string()).collect();
                write!(f, "{}", items.join(" | "))
            }
            Pattern::Mut(inner) => write!(f, "mut {}", inner),
            Pattern::Fields { fields, rest } => {
                let mut items: Vec<String> = fields.iter().map(|(name, pattern, _)| match pattern {
                    Pattern::Literal(Expr { kind: ExprKind::Identifier(bound), .. }) if bound == name => name.clone(),
                    _ => format!("{}: {}", name, pattern),
                }).collect();
                if *rest {
                    items.push("..".to_string());
                }
                write!(f, "{{ {} }}", items.join(", "))
            }
        }
    }
}

/// Statements that can end with a value, like `{ let x = 2; x * 3 }`: the
/// body of a match arm or a branch of an `if`.
#[derive(Clone)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    /// The expression ending the block without `;`, the block's value. `None`
    /// if there's none, like for `{ return x; }`.
    pub value: Option<Box<Expr>>,
}

impl Block {
    /// A block that's only the value `value`, like the arm `Some(x) => x + 1`.
    pub fn of_value(value: Expr) -> Self {
        Block { stmts: vec![], value: Some(Box::new(value)) }
    }
}

impl std::fmt::Debug for Block {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Block({} statements, value {:?})", self.stmts.len(), self.value)
    }
}

#[derive(Debug, Clone)]
pub struct MatchArm {
    pub pattern: Pattern,
    /// The condition after the pattern, like `x > 0` in `Some(x) && x > 0 => ...`.
    /// The arm only runs if it's true, else the next arm is tried.
    pub guard: Option<Box<Expr>>,
    /// The arm's statements and value, a lone expression like in
    /// `Some(x) => x + 1` is a block with only a value.
    pub block: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
    pub ty: Type,
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Self {
        Self { kind, span, ty: Type::Unknown }
    }
}

impl Neg for Expr {
    type Output = Expr;

    /// Negates the expression.
    ///
    /// Number literals are negated right away, so `-5` becomes the literal `-5`.
    /// Anything else gets wrapped in an [`ExprKind::Negation`] that is negated at runtime.
    fn neg(self) -> Expr {
        let span = self.span.clone();
        match self.kind {
            ExprKind::IntLiteral(value)   => Expr::new(ExprKind::IntLiteral(-value), span),
            ExprKind::FloatLiteral(value) => Expr::new(ExprKind::FloatLiteral(-value), span),
            _ => Expr::new(ExprKind::Negation(Box::new(self)), span),
        }
    }
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Boolean(bool),
    /// A byte written as a character, like `'a'`. Always a `uint8`.
    CharLiteral(u8),
    /// Conversion of `value` to the number type `target`.
    ///
    /// Written as `value as target`, or inserted by sema where a value
    /// [widens](Type::widens_to) losslessly. Narrowing ints wrap, float to int
    /// cuts off the fraction and saturates at the target's limits (NaN becomes 0),
    /// `float64` to `float32` rounds and `bool` becomes 0 or 1.
    Convert {
        value: Box<Expr>,
        target: Type,
    },
    /// `(a, b)`, a tuple of the values.
    Tuple(Vec<Expr>),
    /// A `&[T]` looking at the elements of an array or `Vector`, which it
    /// only borrows. Sema creates it for an argument passed as a slice.
    SliceOf(Box<Expr>),
    /// `&[a, b]`, a slice of values made right there, passed to a function.
    /// Sema turns it into the [`ExprKind::SliceOf`] an array of them that lives
    /// until the call ends.
    SliceLiteral(Vec<Expr>),
    /// Float literal, its exact float type is decided by sema from context.
    FloatLiteral(f64),
    Identifier(String),
    /// Integer literal, its exact integer type is decided by sema from context.
    IntLiteral(i64),
    /// `-expr` on anything that isn't a number literal.
    Negation(Box<Expr>),
    /// `!expr`, the opposite of a `bool`.
    Not(Box<Expr>),
    /// `{a, b, c}`, a fixed-size array `T[N]` of the values.
    ArrayLiteral(Vec<Expr>),
    /// `object[index]`. Native on arrays, the byte on a `String`, and a call
    /// of `get` on anything else, like `Vector` and `Buffer`. Sema turns the
    /// latter into the method call.
    Index {
        object: Box<Expr>,
        index: Box<Expr>,
    },
    /// Moves the value onto the heap, giving a `Unique`. Sema creates it from
    /// a call of the built-in `unique(value)`.
    Unique(Box<Expr>),
    /// Moves the value onto the heap with one user, giving a `Shared`. Sema
    /// creates it from a call of the built-in `shared(value)`.
    Shared(Box<Expr>),
    /// The value a reference to a number, bool or char points to, like `x`
    /// in `x + 1` with `x: &int32`. Sema adds it where a value is needed.
    Deref(Box<Expr>),
    /// A reference to the value, which is kept until its function ends, like
    /// `"none"` in `v.at(5) ?? "none"` giving a `&String`. Sema creates it.
    Kept(Box<Expr>),
    /// A new `Buffer` with room for `capacity` elements, of the element type in
    /// this expression's type. Sema creates it from a call of `Buffer<T>(capacity)`.
    NewBuffer(Box<Expr>),
    Print(Box<Expr>),
    Ref(Box<Expr>),
    StringLiteral(String),
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    /// `value is pattern`, whether the value matches the pattern, like
    /// `result is Ok(token)`. The names the pattern binds exist where it's
    /// known to have matched: the rest of an `&&` chain and the body of the
    /// `if`, `while` or `? :` it's the condition of.
    Is {
        value: Box<Expr>,
        pattern: Box<Pattern>,
    },
    /// `return value`, `break` or `continue` as the right side of `??`, like
    /// `items.at(i) ?? break`. Sema makes it the arm of the match `??` becomes
    /// that runs when there's no value.
    Leave(Box<Stmt>),
    /// `if condition { ... } else { ... }`, a statement that runs one of its
    /// branches. An `else if` is an else branch with only that `if` in it.
    If {
        condition: Box<Expr>,
        then_block: Block,
        else_block: Option<Block>,
    },
    /// `condition ? then_value : else_value`, one of the two values. Only the
    /// chosen one is computed.
    Ternary {
        condition: Box<Expr>,
        then_value: Box<Expr>,
        else_value: Box<Expr>,
    },

    Assignment {
        lhs: Box<Expr>,
        rhs: Box<Expr>
    },
    BinaryExpr {
        lhs: Box<Expr>,
        op: Token,
        rhs: Box<Expr>,
    },
    /// A variant without payload, like `Option::None` or `Option<int32>::None`.
    /// Sema turns it into a call of the variant's constructor.
    ColonAccess {
        name: String,
        /// Explicit type arguments of a generic enum, empty otherwise.
        type_args: Vec<Type>,
        tag: String,
    },
    /// `object.field`, where `object` can be any expression like `a.b` or `make()`.
    FieldAccess {
        object: Box<Expr>,
        field: String,
    },
    FunctionCall {
        name: String,
        /// Explicit type arguments like `int64` in `max<int64>(3, 7)`, empty otherwise.
        type_args: Vec<Type>,
        params: Vec<Expr>,
        /// The object a method is called on, like `a.b` in `a.b.get()`. `None`
        /// for free functions and static functions like `Block::create()`.
        receiver: Option<Box<Expr>>,
        mangled: Option<String>,
    },
    ModuleImport {
        name: String,
        module: Vec<Expr>,
        objects: Option<Vec<Expr>>
    },

    EnumInit {
        name: String,
        /// Explicit type arguments of a generic enum, like `int32` in `Option<int32>::Some(5)`.
        type_args: Vec<Type>,
        tag: String,
        value: Box<Expr>
    },
    StructInit {
        class: String,
        /// Explicit type arguments of a generic class, like `int32` in `Box<int32> { value: 5 }`.
        type_args: Vec<Type>,
        fields: Vec<(String, Expr)>,
    },
    /// `(x) => x * 2` or `(a: int32, b: int32) => { ... }`, a function value
    /// of type [`Type::Function`]. Parameters without a type get it from where
    /// the lambda goes, like the parameter of `map`. A function's name used
    /// as a value becomes a lambda calling it.
    Lambda {
        params: Vec<LambdaParam>,
        /// The body as parsed. Sema turns its value into a `return`, so
        /// afterwards it's only statements, like a function's body.
        body: Block,
        /// The variables from around the lambda it uses, with their type
        /// there. It gets copies of them when it's made, a `&T` gives a copy
        /// of the `T`. Filled in by sema.
        captures: Vec<(String, Type)>,
        /// Whether it uses its captures in place instead of copies, so it can
        /// change them and use `self`. Only for a lambda written right in a
        /// call for a parameter the function only calls, which can't outlive
        /// the call, see [`Param::only_called`](crate::param::Param::only_called).
        by_ref: bool,
    },
}

/// A parameter of a [`ExprKind::Lambda`].
#[derive(Debug, Clone)]
pub struct LambdaParam {
    pub name: String,
    /// The type as written, `None` if it comes from where the lambda goes.
    /// Sema fills in the type it has.
    pub ty: Option<Type>,
    pub span: Span,
}

impl Display for ExprKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ExprKind::Boolean(val)                     => write!(f, "{}", val),
            ExprKind::CharLiteral(value)               => write!(f, "'{}'", (*value as char).escape_default()),
            ExprKind::Not(inner)                       => write!(f, "!{}", inner.kind),
            ExprKind::ArrayLiteral(values)             => write!(f, "{{{}}}", values.iter().map(|v| v.kind.to_string()).collect::<Vec<_>>().join(", ")),
            ExprKind::Tuple(values)                    => write!(f, "({})", values.iter().map(|v| v.kind.to_string()).collect::<Vec<_>>().join(", ")),
            ExprKind::Index { object, index }          => write!(f, "{}[{}]", object.kind, index.kind),            ExprKind::Convert { value, target }        => write!(f, "{} as {}", value.kind, target),
            ExprKind::SliceOf(value)                   => write!(f, "{}", value.kind),
            ExprKind::SliceLiteral(values) => {
                let values: Vec<String> = values.iter().map(|v| v.kind.to_string()).collect();
                write!(f, "&[{}]", values.join(", "))
            }
            ExprKind::FloatLiteral(value)              => write!(f, "{:?}", value),
            ExprKind::Identifier(name)                 => write!(f, "{}", name),
            ExprKind::IntLiteral(value)                => write!(f, "{}", value),
            ExprKind::Negation(inner)                  => write!(f, "-{}", inner.kind),
            ExprKind::Unique(inner)                    => write!(f, "unique({})", inner.kind),
            ExprKind::Shared(inner)                    => write!(f, "shared({})", inner.kind),
            ExprKind::Deref(inner)                     => write!(f, "*{}", inner.kind),
            ExprKind::Kept(inner)                      => write!(f, "&{}", inner.kind),
            ExprKind::NewBuffer(capacity)              => write!(f, "Buffer({})", capacity.kind),
            ExprKind::Print(expr)                      => write!(f, "Print({})", expr.kind),
            ExprKind::Ref(inner)                       => write!(f, "&{}", inner.kind),
            ExprKind::StringLiteral(lit)               => write!(f, "\"{}\"", lit),
            ExprKind::Match { scrutinee, .. }          => write!(f, "match {} {{ .. }}", scrutinee.kind),
            ExprKind::Is { value, pattern }            => write!(f, "{} is {}", value.kind, pattern),
            ExprKind::Leave(stmt)                      => write!(f, "{}", stmt.kind),
            ExprKind::If { condition, .. }             => write!(f, "if {} {{ .. }}", condition.kind),
            ExprKind::Ternary { condition, then_value, else_value } =>
                write!(f, "{} ? {} : {}", condition.kind, then_value.kind, else_value.kind),

            ExprKind::Assignment { lhs, rhs }          => write!(f, "Assignment({} = {})", lhs.kind, rhs.kind),
            ExprKind::BinaryExpr { lhs, op, rhs }      => write!(f, "{} {} {}", lhs.kind, op, rhs.kind),
            ExprKind::ColonAccess { name, tag, .. }    => write!(f, "{}::{}", name, tag),
            ExprKind::FieldAccess { object, field }    => write!(f, "{}.{}", object.kind, field),
            ExprKind::FunctionCall { name, .. }        => write!(f, "{}()", name),
            ExprKind::Lambda { params, .. } => {
                let params: Vec<&str> = params.iter().map(|p| p.name.as_str()).collect();
                write!(f, "({}) => ..", params.join(", "))
            }
            ExprKind::ModuleImport { name, .. }              => write!(f, "{}", name),

            ExprKind::EnumInit { name, .. }            => write!(f, "{}(..)", name),
            ExprKind::StructInit { class, .. }         => write!(f, "{} {{ .. }}", class),
        }
    }
}

impl Expr {
    /// Emits the value of this expression, see [`Codegen::codegen`] for the
    /// version that also frees the temporaries it leaves behind.
    fn codegen_value<'ctx>(&self, ctx: &mut CodegenContext<'ctx>) -> Option<Box<BasicValueEnum<'ctx>>> {
        let span = &self.span;
        match &self.kind {
            ExprKind::Boolean(val) => {
                let int = match val {
                    true => 1,
                    false => 0
                };
                Some(Box::new(ctx.context.bool_type().const_int(int, false).into()))
            }
            ExprKind::Identifier(name) => {
                let value = match ctx.load_var(name) {
                    Some(v) => v,
                    None => {
                        let source = ctx.source.clone();
                        CodegenError::UndefinedVariable(name.clone()).throw(&source, span)
                    }
                };
                // `self` of a class's method holds the object's address. Used as a value,
                // like in `take(self)` or `Ok(self)`, it's the object itself
                let by_value = matches!(self.ty, Type::Class(_)) && !self.ty.to_llvm(ctx).is_pointer_type();
                let value = if name == "self" && by_value && value.is_pointer_value() {
                    ctx.builder.build_load(self.ty.to_llvm(ctx), value.into_pointer_value(), "self_value").unwrap()
                } else {
                    value
                };
                // Using a value that owns memory as a value moves it, the variable doesn't own
                // it anymore. Sema made sure it isn't used afterwards
                match ctx.scope.get(name).and_then(|s| s.owned.clone()) {
                    Some(owned) => {
                        ctx.builder.build_store(owned.alive, ctx.context.bool_type().const_int(0, false)).unwrap();
                    }
                    // A match binding looks into the matched value, which keeps an empty
                    // place instead, so freeing it later doesn't free the moved value
                    None if ctx.owns_memory(&self.ty) && value.get_type() == self.ty.to_llvm(ctx) => {
                        let place = ctx.load_var_ptr(name).expect("the binding is in scope");
                        return Some(Box::new(ctx.move_out(place, &self.ty)));
                    }
                    None => {}
                }
                Some(Box::new(value))
            }
            ExprKind::Unique(inner) => {
                let value = *inner.codegen(ctx).unwrap();
                let size = inner.ty.to_llvm(ctx).size_of().expect("heap value has no size");
                let malloc = ctx.libc_function("malloc");
                let heap = ctx.builder.build_call(malloc, &[size.into()], "heap").unwrap()
                    .try_as_basic_value().basic().unwrap().into_pointer_value();
                ctx.builder.build_store(heap, value).unwrap();
                Some(Box::new(heap.into()))
            }
            ExprKind::Shared(inner) => {
                let value = *inner.codegen(ctx).unwrap();
                Some(Box::new(ctx.new_shared(value, &inner.ty).into()))
            }
            ExprKind::Deref(inner) => {
                // The address may point into a temporary, like the Vector of `make()[0]`, which
                // has to live until the value is loaded. `codegen` of the deref frees it after
                let address = inner.codegen_value(ctx).unwrap().into_pointer_value();
                let value_ty = self.ty.to_llvm(ctx);
                Some(Box::new(ctx.builder.build_load(value_ty, address, "deref").unwrap()))
            }
            ExprKind::Kept(inner) => {
                let value = *inner.codegen(ctx).unwrap();
                let slot = ctx.build_entry_alloca(inner.ty.to_llvm(ctx), "kept");
                if ctx.owns_memory(&inner.ty) {
                    // Freed when the function ends, or before it's made again like in a loop
                    let owned = OwnedSlot { slot, alive: ctx.build_entry_flag("kept_alive"), ty: inner.ty.clone() };
                    ctx.emit_drop(&owned);
                    ctx.builder.build_store(owned.alive, ctx.context.bool_type().const_int(1, false)).unwrap();
                    ctx.drop_scopes[0].push(owned);
                }
                ctx.builder.build_store(slot, value).unwrap();
                Some(Box::new(slot.into()))
            }
            ExprKind::NewBuffer(capacity) => {
                let Type::Buffer(element) = &self.ty else {
                    panic!("a new Buffer has the type '{}'", self.ty);
                };
                let capacity = capacity.codegen(ctx).unwrap().into_int_value();
                let element_size = element.to_llvm(ctx).size_of().expect("Buffer element has no size");
                Some(Box::new(ctx.new_buffer(capacity, element_size).into()))
            }
            ExprKind::Convert { value, target } => {
                let llvm_value = *value.codegen(ctx).unwrap();
                Some(Box::new(build_conversion(ctx, llvm_value, &value.ty, target)))
            }
            ExprKind::SliceOf(value) => Some(Box::new(slice_of(ctx, value))),
            ExprKind::SliceLiteral(_) => unreachable!("sema turns `&[...]` into a SliceOf"),
            ExprKind::FloatLiteral(value) => {
                let float_ty = self.ty.to_llvm(ctx).into_float_type();
                Some(Box::new(float_ty.const_float(*value).into()))
            }
            ExprKind::IntLiteral(value) => {
                let int_ty = self.ty.to_llvm(ctx).into_int_type();
                Some(Box::new(int_ty.const_int(*value as u64, true).into()))
            }
            ExprKind::CharLiteral(value) => {
                Some(Box::new(ctx.context.i8_type().const_int(*value as u64, false).into()))
            }
            ExprKind::Not(inner) => {
                let value = inner.codegen(ctx).unwrap().into_int_value();
                Some(Box::new(ctx.builder.build_not(value, "not").unwrap().into()))
            }
            ExprKind::Match { scrutinee, arms } => {
                // Unused as a statement, then there's no value
                if self.ty == Type::Void {
                    codegen_match(ctx, scrutinee, arms, span, None);
                    return None;
                }
                let value_ty = self.ty.to_llvm(ctx);
                let slot = ctx.build_entry_alloca(value_ty, "match_value");
                codegen_match(ctx, scrutinee, arms, span, Some(slot));
                Some(Box::new(ctx.builder.build_load(value_ty, slot, "match_value").unwrap()))
            }
            ExprKind::Is { value, pattern } => Some(Box::new(codegen_is(ctx, value, pattern).into())),
            ExprKind::Leave(_) => unreachable!("sema makes `?? return` a match arm"),
            ExprKind::If { condition, then_block, else_block } => {
                if self.ty == Type::Void {
                    codegen_if(ctx, condition, then_block, else_block.as_ref(), None);
                    return None;
                }
                let value_ty = self.ty.to_llvm(ctx);
                let slot = ctx.build_entry_alloca(value_ty, "if_value");
                codegen_if(ctx, condition, then_block, else_block.as_ref(), Some(slot));
                Some(Box::new(ctx.builder.build_load(value_ty, slot, "if_value").unwrap()))
            }
            // Branches like an `if` whose blocks are only the two values
            ExprKind::Ternary { condition, then_value, else_value } => {
                let then_block = Block::of_value((**then_value).clone());
                let else_block = Block::of_value((**else_value).clone());
                if self.ty == Type::Void {
                    codegen_if(ctx, condition, &then_block, Some(&else_block), None);
                    return None;
                }
                let value_ty = self.ty.to_llvm(ctx);
                let slot = ctx.build_entry_alloca(value_ty, "ternary_value");
                codegen_if(ctx, condition, &then_block, Some(&else_block), Some(slot));
                Some(Box::new(ctx.builder.build_load(value_ty, slot, "ternary_value").unwrap()))
            }
            ExprKind::ArrayLiteral(values) => {
                let mut array = self.ty.to_llvm(ctx).into_array_type().get_undef();
                for (i, value) in values.iter().enumerate() {
                    let value = *value.codegen(ctx).unwrap();
                    array = ctx.builder.build_insert_value(array, value, i as u32, "array").unwrap().into_array_value();
                }
                Some(Box::new(array.into()))
            }
            ExprKind::Tuple(values) => {
                let mut tuple = self.ty.to_llvm(ctx).into_struct_type().get_undef();
                for (i, value) in values.iter().enumerate() {
                    let value = *value.codegen(ctx).unwrap();
                    tuple = ctx.builder.build_insert_value(tuple, value, i as u32, "tuple").unwrap().into_struct_value();
                }
                Some(Box::new(tuple.into()))
            }
            ExprKind::Index { object, index } => {
                // The element moves out of the array, sema made sure the array isn't used afterwards
                let element_ptr = element_address(ctx, object, index, span);
                Some(Box::new(ctx.move_out(element_ptr, &self.ty)))
            }
            ExprKind::Negation(inner) => {
                let value = *inner.codegen(ctx).unwrap();
                let negated: BasicValueEnum = match &self.ty {
                    Type::Float { .. } => ctx.builder.build_float_neg(value.into_float_value(), "tmpneg").unwrap().into(),
                    _ => ctx.builder.build_int_neg(value.into_int_value(), "tmpneg").unwrap().into(),
                };
                Some(Box::new(negated))
            }
            ExprKind::Print(expr) => {
                let printfn = match ctx.module.get_function("printf") {
                    Some(x) => x,
                    None => create_printfn(ctx),
                };

                match &expr.ty {
                    Type::Bool => {
                        // The value is only known at runtime, so pick the string there
                        let value = expr.codegen(ctx).unwrap().into_int_value();
                        let true_str = ctx.builder.build_global_string_ptr("true", "true_str").unwrap();
                        let false_str = ctx.builder.build_global_string_ptr("false", "false_str").unwrap();
                        let chosen = ctx.builder.build_select(
                            value,
                            true_str.as_pointer_value(),
                            false_str.as_pointer_value(),
                            "bool_str",
                        ).unwrap();

                        let fmt = ctx.builder.build_global_string_ptr("%s\n", "fmt").unwrap();
                        ctx.builder.build_call(
                            printfn,
                            &[fmt.as_pointer_value().into(), chosen.into()],
                            "printFn",
                        ).unwrap();
                    }
                    Type::Enum(name) => {
                        let printer_name = format!("__print_{}", name);
                        let printer = match ctx.module.get_function(&printer_name) {
                            Some(f) => f,
                            None => create_enum_printer(ctx, name, printfn),
                        };
                        let ptr = match expr.codegen_place(ctx) {
                            Some(p) => p,
                            // A value like a call's result, freed after printing if it owns memory
                            None => {
                                let val = *expr.codegen(ctx).unwrap();
                                if ctx.owns_memory(&expr.ty) {
                                    ctx.push_temporary(val, &expr.ty);
                                    ctx.temporaries.last().unwrap().0
                                } else {
                                    let ty = expr.ty.to_llvm(ctx);
                                    let tmp = ctx.build_entry_alloca(ty, "tmp_enum");
                                    ctx.builder.build_store(tmp, val).unwrap();
                                    tmp
                                }
                            }
                        };
                        ctx.builder.build_call(printer, &[ptr.into()], "").unwrap();
                    }
                    // A `&Option<T>` already is the address the printer takes
                    Type::Ref(inner) if matches!(inner.as_ref(), Type::Enum(_)) => {
                        let Type::Enum(name) = inner.as_ref() else { unreachable!() };
                        let printer = match ctx.module.get_function(&format!("__print_{}", name)) {
                            Some(f) => f,
                            None => create_enum_printer(ctx, name, printfn),
                        };
                        let ptr = expr.codegen(ctx).unwrap().into_pointer_value();
                        ctx.builder.build_call(printer, &[ptr.into()], "").unwrap();
                    }
                    ty if ty.is_string() || matches!(ty, Type::Ref(inner) if inner.is_string()) => {
                        let string = borrowed_string(ctx, expr);
                        print_string(ctx, string, "\n");
                    }
                    _ => {
                        let expr_value = expr.codegen(ctx).unwrap();
                        let signed = !matches!(expr.ty, Type::Int { signed: false, .. });
                        let expr_value = promote_vararg(ctx, *expr_value, signed);
                        let formatter = expr.ty.formatter().unwrap_or_else(|| CodegenError::UndefinedFormatter(expr.ty.clone()).throw(&ctx.source, span));
                        let format_str = ctx.builder.build_global_string_ptr((formatter.to_owned() + &"\n").as_str(), "fmt").unwrap();
                        let args = &[format_str.as_pointer_value().into(), expr_value.into()];
                        ctx.builder.build_call(printfn, args, "printFn").unwrap();
                    }
                }

                None
            }
            // `self` holds the address of its object already
            ExprKind::Ref(inner) if matches!(&inner.kind, ExprKind::Identifier(name) if name == "self") =>
                Some(Box::new(variable_address(ctx, "self", &inner.span).into())),
            ExprKind::Ref(inner) => {
                let ptr = inner.codegen_place(ctx)
                    .unwrap_or_else(|| panic!("'&' operand is not a place expression"));
                Some(Box::new(ptr.into()))
            },
            ExprKind::StringLiteral(lit) => Some(Box::new(ctx.string_literal(lit))),

            ExprKind::Assignment { lhs, rhs } => {
                let ptr = lhs.codegen_place(ctx)
                    .unwrap_or_else(|| panic!("assignment lhs is not a place expression"));
                let llvm_val = *rhs.codegen(ctx).unwrap();

                // An owning variable frees its old value before owning the new one
                let owned = match &lhs.kind {
                    ExprKind::Identifier(name) => ctx.scope.get(name).and_then(|s| s.owned.clone()),
                    _ => None,
                };
                if let Some(owned) = &owned {
                    ctx.emit_drop(owned);
                } else if matches!(lhs.kind, ExprKind::FieldAccess { .. } | ExprKind::Index { .. } | ExprKind::Deref(_)) && ctx.owns_memory(&lhs.ty) {
                    // So does an owning field or the value behind a `mut &`, its owner keeps owning only the new value
                    ctx.drop_in_place(ptr, &lhs.ty);
                }
                ctx.builder.build_store(ptr, llvm_val).unwrap();
                if let Some(owned) = &owned {
                    ctx.builder.build_store(owned.alive, ctx.context.bool_type().const_int(1, false)).unwrap();
                }

                None
            },
            ExprKind::BinaryExpr { lhs, op, rhs } if op.is_logical() => {
                Some(Box::new(build_logical(ctx, op, lhs, rhs).into()))
            }
            ExprKind::BinaryExpr { lhs, op, rhs } if matches!(op, Token::EqEq | Token::NotEq) && compares_contents(&lhs.ty, &rhs.ty) => {
                let (a, b) = (compared_address(ctx, lhs), compared_address(ctx, rhs));
                let equal = ctx.values_equal(a, b, without_refs(&lhs.ty));
                let result = if *op == Token::NotEq { ctx.builder.build_not(equal, "not_equal").unwrap() } else { equal };
                Some(Box::new(result.into()))
            }
            ExprKind::BinaryExpr { lhs, op, rhs } => {
                let lhs_value = *lhs.codegen(ctx).unwrap();
                let rhs_value = *rhs.codegen(ctx).unwrap();

                if op.is_comparison() {
                    return Some(Box::new(build_comparison(ctx, op, lhs_value, rhs_value, &lhs.ty).into()));
                }

                // Sema made both sides the same type as the whole expression.
                let result: BasicValueEnum = match (&self.ty, op) {
                    (Type::Int { signed, .. }, _) => {
                        let (l, r) = (lhs_value.into_int_value(), rhs_value.into_int_value());
                        match op {
                            Token::Plus     => ctx.builder.build_int_add(l, r, "tmpadd"),
                            Token::Minus    => ctx.builder.build_int_sub(l, r, "tmpsub"),
                            Token::Multiply => ctx.builder.build_int_mul(l, r, "tmpmul"),
                            Token::Divide if *signed => ctx.builder.build_int_signed_div(l, r, "tmpdiv"),
                            Token::Divide   => ctx.builder.build_int_unsigned_div(l, r, "tmpdiv"),
                            Token::Percent if *signed => ctx.builder.build_int_signed_rem(l, r, "tmprem"),
                            Token::Percent  => ctx.builder.build_int_unsigned_rem(l, r, "tmprem"),
                            Token::Caret    => ctx.builder.build_xor(l, r, "tmpxor"),
                            other => {
                                let source = ctx.source.clone();
                                CodegenError::UnsupportedOperator(other.to_string()).throw(&source, span)
                            }
                        }.unwrap().into()
                    }
                    (Type::Float { .. }, _) => {
                        let (l, r) = (lhs_value.into_float_value(), rhs_value.into_float_value());
                        match op {
                            Token::Plus     => ctx.builder.build_float_add(l, r, "tmpadd"),
                            Token::Minus    => ctx.builder.build_float_sub(l, r, "tmpsub"),
                            Token::Multiply => ctx.builder.build_float_mul(l, r, "tmpmul"),
                            Token::Divide   => ctx.builder.build_float_div(l, r, "tmpdiv"),
                            Token::Percent  => ctx.builder.build_float_rem(l, r, "tmprem"),
                            other => {
                                let source = ctx.source.clone();
                                CodegenError::UnsupportedOperator(other.to_string()).throw(&source, span)
                            }
                        }.unwrap().into()
                    }
                    // Exactly one of the two is true
                    (Type::Bool, Token::Caret) => {
                        ctx.builder.build_xor(lhs_value.into_int_value(), rhs_value.into_int_value(), "tmpxor").unwrap().into()
                    }
                    (_, other) => {
                        let source = ctx.source.clone();
                        CodegenError::UnsupportedOperator(other.to_string()).throw(&source, span)
                    }
                };
                Some(Box::new(result))
            }
            // The limits of an integer type, like `int32::MAX`
            ExprKind::ColonAccess { tag, .. } if self.ty.int_limit(tag).is_some() => {
                let bits = self.ty.int_limit(tag).expect("checked by the guard");
                let int_ty = self.ty.to_llvm(ctx).into_int_type();
                Some(Box::new(int_ty.const_int(bits, false).into()))
            }
            ExprKind::ColonAccess { .. } => {
                unreachable!("ColonAccess must be lowered to a constructor call by sema before codegen")
            }
            ExprKind::FieldAccess { object, field } => {
                // The field moves out of its object, which keeps an empty field. Sema made
                // sure the object is a temporary or isn't used afterwards
                let (field_ptr, _) = field_address(ctx, object, field, span);
                Some(Box::new(ctx.move_out(field_ptr, &self.ty)))
            }
            ExprKind::FunctionCall { name: _, type_args: _, params, receiver, mangled } => {
                let mangled = mangled.as_ref()
                    .expect("function call mangled name missing — sema must run first");

                // `x.clone()` copies the receiver with everything it owns
                // The length of a slice is part of it
                if mangled == SLICE_LEN {
                    let receiver = receiver.as_ref().expect("len has a receiver");
                    let slice_ty = match &receiver.ty {
                        Type::Ref(inner) => (**inner).clone(),
                        other => other.clone(),
                    };
                    let slice = borrowed_value(ctx, receiver, &slice_ty).into_struct_value();
                    return Some(Box::new(ctx.builder.build_extract_value(slice, 1, "len").unwrap()));
                }
                if mangled == CLONE || mangled == COPY {
                    let receiver = receiver.as_ref().expect("clone has a receiver");
                    let original = borrowed_value(ctx, receiver, &self.ty);
                    return Some(Box::new(ctx.deep_clone(original, &self.ty)));
                }
                // The binding's value moves out of the place it's part of, which is zeroed: zero owns
                // nothing, so freeing the place's old value right after leaves the moved value alone
                if mangled == TAKE {
                    let binding = receiver.as_ref().expect("take has the binding as receiver");
                    let slot = binding.codegen_place(ctx).expect("a taken binding is a place");
                    return Some(Box::new(ctx.move_out(slot, &self.ty)));
                }
                // `u.take()` moves the value out of the `Unique` and frees its box
                if mangled == UNIQUE_TAKE {
                    let unique = receiver.as_ref().expect("take has the Unique as receiver");
                    let ptr = unique.codegen(ctx).unwrap().into_pointer_value();
                    let value = ctx.builder.build_load(self.ty.to_llvm(ctx), ptr, "unboxed").unwrap();
                    let free = ctx.libc_function("free");
                    ctx.builder.build_call(free, &[ptr.into()], "").unwrap();
                    return Some(Box::new(value));
                }
                if mangled == CALL_VALUE {
                    let callee = receiver.as_ref().expect("a call of a function value has it as receiver");
                    return codegen_value_call(ctx, callee, params).map(Box::new);
                }
                // A `Shared` or `Unique` points to its value, that's the reference
                if mangled == GET {
                    let receiver = receiver.as_ref().expect("get has a receiver");
                    let holder = match &receiver.ty {
                        Type::Ref(inner) => (**inner).clone(),
                        other => other.clone(),
                    };
                    return Some(Box::new(borrowed_value(ctx, receiver, &holder)));
                }
                // Methods of `Buffer` are built in, sema marks them like `Buffer.get`
                if let Some(method) = mangled.strip_prefix("Buffer.") {
                    let receiver = receiver.as_ref().expect("Buffer methods have a receiver");
                    return codegen_buffer_method(ctx, method, receiver, params, span).map(Box::new);
                }
                if let Some((function, fn_type)) = ctx.externs.get(mangled).copied() {
                    let result = codegen_extern_call(ctx, function, fn_type, mangled, params);
                    // A returned C string becomes a String, a pointer for an `Option` of an extern type
                    // `None` if it's null
                    return match result {
                        Some(c_string) if self.ty.is_string() => Some(Box::new(ctx.from_c_string(c_string.into_pointer_value()).into())),
                        Some(pointer) if ctx.nullable_handle(&self.ty) => Some(Box::new(ctx.option_of_pointer(pointer.into_pointer_value(), &self.ty))),
                        other => other.map(Box::new),
                    };
                }

                // A method gets the address of its receiver as `self`
                let target_has_self = ctx.func_has_self(mangled);
                let parent_sym = match receiver {
                    // A Buffer's methods get the slot holding it, like a `&Buffer`
                    Some(receiver) if target_has_self && matches!(receiver.ty, Type::Buffer(_)) => Some(buffer_slot(ctx, receiver, span)),
                    Some(receiver) if target_has_self => Some(object_address(ctx, receiver, span)),
                    _ => None,
                };
                // Put all Params into the function (parent is always first parent)
                let mut llvm_params: Vec<BasicMetadataValueEnum> = match parent_sym {
                    Some(sym) => vec![sym.into()],
                    None => Vec::new()
                };

                let decl_info: Option<Vec<(String, Type, Option<Expr>)>> = ctx
                    .load_func_params(mangled)
                    .map(|ps| ps.iter()
                        .map(|p| (p.name.clone(), p.ty.clone(), p.value.as_ref().map(|v| *v.clone())))
                        .collect());

                match decl_info {
                    Some(infos) => {
                        let arg_infos: Vec<_> = infos.iter().filter(|(n, _, _)| n != "self").collect();
                        for (i, (_, def_ty, default)) in arg_infos.iter().enumerate() {
                            let value: BasicValueEnum = match params.get(i) {
                                Some(passed) => codegen_argument(ctx, passed, def_ty),
                                None => {
                                    let default_expr = default.as_ref().unwrap_or_else(|| {
                                        let source = ctx.source.clone();
                                        CodegenError::MissingArgument { index: i, function: mangled.clone() }
                                            .throw(&source, span)
                                    });
                                    *default_expr.codegen(ctx).unwrap()
                                }
                            };
                            llvm_params.push(value.into());
                        }
                    }
                    None => {
                        for param in params {
                            llvm_params.push((*param.codegen(ctx).unwrap()).into());
                        }
                    }
                }

                // Built-ins have their own LLVM names, so they don't clash with C functions
                let function = match ctx.module.get_function(&function_symbol(mangled)).or_else(|| ctx.module.get_function(&runtime::symbol(mangled))) {
                    Some(f) => f,
                    None => {
                        let source = ctx.source.clone();
                        CodegenError::UndefinedFunction(mangled.clone()).throw(&source, span)
                    }
                };

                let return_val = ctx.builder.build_call(function, &llvm_params, "fn")
                    .unwrap_or_else(|_| panic!("function '{}' could not be called", mangled));
                Some(Box::new(return_val.try_as_basic_value().basic()?))
            }
            ExprKind::ModuleImport { .. } => None,
            ExprKind::EnumInit { .. } => {
                unreachable!("EnumInit must be lowered to FunctionCall by sema before codegen")
            }
            ExprKind::StructInit { .. } => {
                unreachable!("StructInit must be lowered to FunctionCall by sema before codegen")
            }
            ExprKind::Lambda { params, body, captures, by_ref: false } => Some(Box::new(codegen_lambda(ctx, &self.ty, params, &body.stmts, captures, span))),
            ExprKind::Lambda { params, body, captures, by_ref: true } => Some(Box::new(codegen_ref_lambda(ctx, &self.ty, params, &body.stmts, captures))),
        }
    }
}

/// The value passed for `passed` to a parameter of type `def_ty`: its
/// address for a `&` parameter, if it isn't a reference already, else the
/// value itself.
fn codegen_argument<'ctx>(ctx: &mut CodegenContext<'ctx>, passed: &Expr, def_ty: &Type) -> BasicValueEnum<'ctx> {
    let needs_ref = matches!(def_ty, Type::Ref(_)) && !matches!(passed.ty, Type::Ref(_));
    // `self` of a class method holds the object's address, that's the reference
    let holds_address = match &passed.kind {
        ExprKind::Identifier(name) => ctx.scope.get(name)
            .is_some_and(|s| s.ty.is_pointer_type() && !passed.ty.to_llvm(ctx).is_pointer_type()),
        _ => false,
    };
    if needs_ref && holds_address {
        let ExprKind::Identifier(name) = &passed.kind else { unreachable!() };
        return variable_address(ctx, name, &passed.span).into();
    }
    if !needs_ref {
        return *passed.codegen(ctx).unwrap();
    }
    match passed.codegen_place(ctx) {
        Some(ptr) => ptr.into(),
        // A value like a call's result is lent from a slot, freed when the expression ends
        None => {
            let value = *passed.codegen(ctx).unwrap();
            if ctx.owns_memory(&passed.ty) {
                ctx.push_temporary(value, &passed.ty);
                ctx.temporaries.last().unwrap().0.into()
            } else {
                let slot = ctx.build_entry_alloca(value.get_type(), "lent");
                ctx.builder.build_store(slot, value).unwrap();
                slot.into()
            }
        }
    }
}

/// Calls the function value `callee` with `args`, see [`CALL_VALUE`]. Gives
/// its result, `None` if it gives nothing.
fn codegen_value_call<'ctx>(ctx: &mut CodegenContext<'ctx>, callee: &Expr, args: &[Expr]) -> Option<BasicValueEnum<'ctx>> {
    let fn_ty = without_refs(&callee.ty).clone();
    let Type::Function { params, .. } = &fn_ty else { unreachable!("sema only calls function values") };
    let value = borrowed_value(ctx, callee, &fn_ty).into_struct_value();
    let code = ctx.builder.build_extract_value(value, 0, "code").unwrap().into_pointer_value();
    let captures = ctx.builder.build_extract_value(value, 1, "captures").unwrap();
    let mut llvm_args: Vec<BasicMetadataValueEnum> = vec![captures.into()];
    for (arg, ty) in args.iter().zip(params) {
        llvm_args.push(codegen_argument(ctx, arg, ty).into());
    }
    let result = ctx.builder.build_indirect_call(ctx.function_code_type(&fn_ty), code, &llvm_args, "called").unwrap();
    result.try_as_basic_value().basic()
}

/// Generates the code of a lambda with the type `ty`, the parameters `params`
/// and the checked `body`, and gives the function value made of it.
///
/// Its captures are copied right here, from the variables of the same names.
/// The lambda reads them in place, like other variables.
fn codegen_lambda<'ctx>(ctx: &mut CodegenContext<'ctx>, ty: &Type, params: &[LambdaParam], body: &[Stmt], captures: &[(String, Type)], span: &Span) -> BasicValueEnum<'ctx> {
    let ptr_ty = ctx.context.ptr_type(AddressSpace::default());
    let captured: Vec<Type> = captures.iter().map(|(_, ty)| without_refs(ty).clone()).collect();
    let captures_ty = Type::Tuple(captured.clone());

    let captures_ptr = if captures.is_empty() {
        ptr_ty.const_null()
    } else {
        let tuple_ty = captures_ty.to_llvm(ctx).into_struct_type();
        let mut tuple = tuple_ty.get_undef();
        for (i, ((name, outer_ty), ty)) in captures.iter().zip(&captured).enumerate() {
            let variable = Expr { kind: ExprKind::Identifier(name.clone()), span: span.clone(), ty: outer_ty.clone() };
            let value = borrowed_value(ctx, &variable, ty);
            let copy = ctx.deep_clone(value, ty);
            tuple = ctx.builder.build_insert_value(tuple, copy, i as u32, "captured").unwrap().into_struct_value();
        }
        ctx.new_captures(tuple.into(), &captures_ty)
    };

    build_lambda(ctx, ty, params, body, captures_ptr, !captures.is_empty(), |ctx, place| {
        let tuple_ty = captures_ty.to_llvm(ctx).into_struct_type();
        for (i, ((name, _), ty)) in captures.iter().zip(&captured).enumerate() {
            let slot = ctx.builder.build_struct_gep(tuple_ty, place, i as u32, name).unwrap();
            ctx.push_var(name.clone(), ty.to_llvm(ctx), slot, ty.class_name());
        }
    })
}

/// Generates the code of a lambda using its captures in place, see
/// [`ExprKind::Lambda`]'s `by_ref`, and gives the function value made of it.
///
/// It gets the addresses of the variables, and of the flags of the ones owning
/// memory, and uses them like the code around it does. It never frees them,
/// a new value it gives one frees the old one like any assignment.
fn codegen_ref_lambda<'ctx>(ctx: &mut CodegenContext<'ctx>, ty: &Type, params: &[LambdaParam], body: &[Stmt], captures: &[(String, Type)]) -> BasicValueEnum<'ctx> {
    let symbols: Vec<(String, Symbol<'ctx>)> = captures.iter()
        .map(|(name, _)| (name.clone(), ctx.scope.get(name).cloned().expect("sema checked the captured variable exists")))
        .collect();
    let mut addresses = Vec::new();
    for (_, symbol) in &symbols {
        addresses.push(symbol.ptr);
        if let Some(owned) = &symbol.owned {
            addresses.push(owned.alive);
        }
    }
    // Only addresses, there's nothing to free
    let addresses_ty = Type::Tuple(vec![Type::Ref(Box::new(Type::Bool)); addresses.len()]);
    let captures_ptr = if addresses.is_empty() {
        ctx.context.ptr_type(AddressSpace::default()).const_null()
    } else {
        let tuple_ty = addresses_ty.to_llvm(ctx).into_struct_type();
        let mut tuple = tuple_ty.get_undef();
        for (i, address) in addresses.iter().enumerate() {
            tuple = ctx.builder.build_insert_value(tuple, *address, i as u32, "address").unwrap().into_struct_value();
        }
        ctx.new_captures(tuple.into(), &addresses_ty)
    };

    build_lambda(ctx, ty, params, body, captures_ptr, !addresses.is_empty(), |ctx, place| {
        let tuple_ty = addresses_ty.to_llvm(ctx).into_struct_type();
        let ptr_ty = ctx.context.ptr_type(AddressSpace::default());
        let mut next = 0;
        let mut load_address = |ctx: &mut CodegenContext<'ctx>, name: &str| {
            let slot = ctx.builder.build_struct_gep(tuple_ty, place, next, name).unwrap();
            next += 1;
            ctx.builder.build_load(ptr_ty, slot, name).unwrap().into_pointer_value()
        };
        for (name, symbol) in symbols {
            let ptr = load_address(ctx, &name);
            let owned = symbol.owned.map(|owned| OwnedSlot { slot: ptr, alive: load_address(ctx, &format!("{}_alive", name)), ty: owned.ty });
            ctx.scope.insert(name, Symbol { ty: symbol.ty, ptr, class_name: symbol.class_name, owned });
        }
    })
}

/// Generates the function of a lambda with the type `ty`, the parameters
/// `params` and the checked `body`, and gives the function value of it with
/// `captures_ptr`. If `has_captures`, `bind_captures` makes the variables of
/// the captures, given where they are.
fn build_lambda<'ctx>(ctx: &mut CodegenContext<'ctx>, ty: &Type, params: &[LambdaParam], body: &[Stmt], captures_ptr: PointerValue<'ctx>,
                      has_captures: bool, bind_captures: impl FnOnce(&mut CodegenContext<'ctx>, PointerValue<'ctx>)) -> BasicValueEnum<'ctx> {
    let Type::Function { params: param_types, ret } = ty else { unreachable!("a lambda has a function type") };
    let function = ctx.module.add_function("lava.lambda", ctx.function_code_type(ty), Some(Linkage::Private));
    let prev_block = ctx.builder.get_insert_block().expect("a lambda is made inside a function");
    // Like a function, it has its own variables, values to free and loops
    let prev_scope = ctx.scope.clone();
    let prev_drops = std::mem::replace(&mut ctx.drop_scopes, vec![Vec::new()]);
    let prev_loops = std::mem::take(&mut ctx.loops);
    let prev_temporaries = std::mem::take(&mut ctx.temporaries);
    let prev_pending = std::mem::take(&mut ctx.pending_is);
    let prev_keep = std::mem::replace(&mut ctx.keep_is_bindings, false);
    ctx.builder.position_at_end(ctx.context.append_basic_block(function, "entry"));

    if has_captures {
        let place = function.get_nth_param(0).unwrap().into_pointer_value();
        bind_captures(ctx, place);
    }
    for (i, (param, ty)) in params.iter().zip(param_types).enumerate() {
        let llvm_ty = ty.to_llvm(ctx);
        let value = function.get_nth_param(i as u32 + 1).unwrap();
        let slot = ctx.builder.build_alloca(llvm_ty, &param.name).unwrap();
        ctx.builder.build_store(slot, value).unwrap();
        // What's passed in belongs to the lambda now, like for a function
        if ctx.owns_memory(ty) {
            ctx.push_owned_var(param.name.clone(), slot, ty.clone());
        } else {
            ctx.push_var(param.name.clone(), llvm_ty, slot, ty.class_name());
        }
    }
    for stmt in body {
        stmt.codegen(ctx);
    }
    if ctx.builder.get_insert_block().and_then(|b| b.get_terminator()).is_none() {
        ctx.emit_all_drops();
        if **ret == Type::Void {
            ctx.builder.build_return(None).unwrap();
        } else {
            // Sema made sure every way through it returns
            ctx.builder.build_unreachable().unwrap();
        }
    }

    ctx.builder.position_at_end(prev_block);
    ctx.scope = prev_scope;
    ctx.drop_scopes = prev_drops;
    ctx.loops = prev_loops;
    ctx.temporaries = prev_temporaries;
    ctx.pending_is = prev_pending;
    ctx.keep_is_bindings = prev_keep;

    let value = ctx.function_value_type().get_undef();
    let value = ctx.builder.build_insert_value(value, function.as_global_value().as_pointer_value(), 0, "function").unwrap();
    ctx.builder.build_insert_value(value, captures_ptr, 1, "function").unwrap().into_struct_value().into()
}

impl Codegen for Expr {
    /// Emits the value of this expression and frees the owning temporaries
    /// created on the way, like the `Unique` returned by `v.get(0)` in `v.get(0).x`.
    fn codegen<'ctx, 'a>(&self, ctx: &'a mut CodegenContext<'ctx>) -> Option<Box<BasicValueEnum<'ctx>>> {
        // A slice only looks at its array, a temporary one like of `&[a, b]` has
        // to live until the call it's passed to ends, which frees it then
        if matches!(self.kind, ExprKind::SliceOf(_)) {
            return self.codegen_value(ctx);
        }
        // The `is` expressions in it only bind names if it's a condition keeping them
        let keep_is = std::mem::take(&mut ctx.keep_is_bindings);
        let is_mark = ctx.pending_is.len();
        let mark = ctx.temporaries.len();
        let value = self.codegen_value(ctx);
        // A reference may point into a temporary, like `v.get(0)` of a vector made
        // right there. Those stay until the expression around it or the statement ends
        if !matches!(self.ty, Type::Ref(_)) {
            ctx.drop_temporaries(mark);
        }
        if !keep_is {
            ctx.pending_is.truncate(is_mark);
        }
        value
    }

    fn codegen_place<'ctx>(&self, ctx: &mut CodegenContext<'ctx>)
              -> Option<PointerValue<'ctx>> {
        let span = &self.span;
        match &self.kind {
            ExprKind::Identifier(name) => {
                match ctx.load_var_ptr(name) {
                    Some(v) => Some(v),
                    None => {
                        let source = ctx.source.clone();
                        CodegenError::UndefinedVariable(name.clone()).throw(&source, span)
                    }
                }
            }
            ExprKind::FieldAccess { object, field } => {
                Some(field_address(ctx, object, field, span).0)
            }
            ExprKind::Index { object, index } => Some(element_address(ctx, object, index, span)),
            // `p = value` through a `mut p: &T`, the reference is the place
            ExprKind::Deref(inner) => Some(inner.codegen_value(ctx).unwrap().into_pointer_value()),
            _ => None,
        }
    }
}

/// Address of the element at `index` of the array `object`, also through a
/// reference or `Unique`. Stops the program if the index is out of bounds.
fn element_address<'ctx>(ctx: &mut CodegenContext<'ctx>, object: &Expr, index: &Expr, span: &Span) -> PointerValue<'ctx> {
    let array = match &object.ty {
        Type::Ref(inner) | Type::Unique(inner) | Type::Shared(inner) => inner.as_ref().clone(),
        other => other.clone(),
    };
    // A slice holds the address of its elements and their count
    let slice = match &array {
        Type::Slice(element) => {
            let value = borrowed_value(ctx, object, &array).into_struct_value();
            let data = ctx.builder.build_extract_value(value, 0, "data").unwrap().into_pointer_value();
            let len = ctx.builder.build_extract_value(value, 1, "len").unwrap().into_int_value();
            Some((element.as_ref().clone(), data, len))
        }
        _ => None,
    };

    // Any integer type indexes, as a 64 bit number. A negative one is out of bounds too.
    let raw = index.codegen(ctx).unwrap().into_int_value();
    let i64_ty = ctx.context.i64_type();
    let index_value = match &index.ty {
        Type::Int { bits: 64, .. } => raw,
        Type::Int { signed: true, .. } => ctx.builder.build_int_s_extend(raw, i64_ty, "index").unwrap(),
        _ => ctx.builder.build_int_z_extend(raw, i64_ty, "index").unwrap(),
    };
    if let Some((element, data, len)) = slice {
        ctx.build_slice_bounds_check(index_value, len);
        return unsafe { ctx.builder.build_in_bounds_gep(element.to_llvm(ctx), data, &[index_value], "element").unwrap() };
    }

    let Type::Array(_, len) = array else {
        panic!("indexing '{}' reached codegen, sema turns it into a method call", object.ty);
    };
    let base = object_address(ctx, object, span);
    ctx.build_array_bounds_check(index_value, len);

    let zero = i64_ty.const_zero();
    unsafe { ctx.builder.build_in_bounds_gep(array.to_llvm(ctx), base, &[zero, index_value], "element").unwrap() }
}

/// The `&[T]` of the elements of `value`, an array or `Vector`, also behind a
/// reference: the address of its first element and how many there are.
fn slice_of<'ctx>(ctx: &mut CodegenContext<'ctx>, value: &Expr) -> BasicValueEnum<'ctx> {
    let ty = match &value.ty {
        Type::Ref(inner) => (**inner).clone(),
        other => other.clone(),
    };
    // Where the array or Vector is, only borrowed
    let address = match &value.kind {
        _ if matches!(value.ty, Type::Ref(_)) => value.codegen(ctx).unwrap().into_pointer_value(),
        ExprKind::Identifier(name) => variable_address(ctx, name, &value.span),
        _ => match value.codegen_place(ctx) {
            Some(place) => place,
            // A temporary like a call's result, freed when the expression ends
            None => {
                let result = *value.codegen(ctx).unwrap();
                ctx.push_temporary(result, &ty);
                ctx.temporaries.last().unwrap().0
            }
        },
    };
    let i64_ty = ctx.context.i64_type();
    let (data, len) = match &ty {
        Type::Array(_, len) => {
            let zero = i64_ty.const_zero();
            let first = unsafe { ctx.builder.build_in_bounds_gep(ty.to_llvm(ctx), address, &[zero, zero], "first").unwrap() };
            (first, i64_ty.const_int(*len, false))
        }
        Type::Class(name) => {
            // The prelude's `Vector`: its Buffer of elements and its length
            let field = |field: &str| ctx.classes.get(name)
                .and_then(|fields| fields.iter().position(|(n, _)| n == field))
                .unwrap_or_else(|| panic!("'{}' has no field '{}'", name, field)) as u32;
            let struct_ty = ctx.module.get_struct_type(name).expect("Vector struct not defined");
            let data_ptr = ctx.builder.build_struct_gep(struct_ty, address, field("data"), "data").unwrap();
            let ptr_ty = ctx.context.ptr_type(AddressSpace::default());
            let header = ctx.builder.build_load(ptr_ty, data_ptr, "buffer").unwrap().into_pointer_value();
            let length_ptr = ctx.builder.build_struct_gep(struct_ty, address, field("length"), "length").unwrap();
            let len = ctx.builder.build_load(i64_ty, length_ptr, "length").unwrap().into_int_value();
            (ctx.buffer_data(header), len)
        }
        other => panic!("a slice of '{}' reached codegen, sema only makes them of arrays and Vectors", other),
    };
    let slice = ctx.slice_type().get_undef();
    let slice = ctx.builder.build_insert_value(slice, data, 0, "slice").unwrap();
    ctx.builder.build_insert_value(slice, len, 1, "slice").unwrap().into_struct_value().into()
}

/// Address of the value of the variable `name`, for accessing its fields or
/// passing it as `self`.
///
/// A variable holding a pointer to an object (`self` of a class method, a
/// reference or a `Unique`) gives that pointer. Every other variable, Strings
/// too, gives the address of its own stack slot.
fn variable_address<'ctx>(ctx: &mut CodegenContext<'ctx>, name: &str, span: &Span) -> PointerValue<'ctx> {
    let (ty, ptr, points_to_object) = match ctx.scope.get(name) {
        Some(s) => (s.ty, s.ptr, s.class_name.is_some() || s.owned.is_some()),
        None => {
            let source = ctx.source.clone();
            CodegenError::UndefinedVariable(name.to_string()).throw(&source, span)
        }
    };
    if ty.is_pointer_type() && points_to_object {
        ctx.builder.build_load(ty, ptr, "object").unwrap().into_pointer_value()
    } else {
        ptr
    }
}

/// Address of the slot holding the `Buffer` that `object` evaluates to, which
/// is what a `&Buffer` holds and what methods of impls for `Buffer<T>` get as
/// `self`. Inside such a method `self` is that address already. A temporary
/// like a call's result is kept in a slot until the expression ends.
fn buffer_slot<'ctx>(ctx: &mut CodegenContext<'ctx>, object: &Expr, span: &Span) -> PointerValue<'ctx> {
    if let ExprKind::Identifier(name) = &object.kind {
        return match ctx.scope.get(name) {
            Some(symbol) => symbol.ptr,
            None => {
                let source = ctx.source.clone();
                CodegenError::UndefinedVariable(name.to_string()).throw(&source, span)
            }
        };
    }
    if let Some(place) = object.codegen_place(ctx) {
        return place;
    }
    let value = *object.codegen(ctx).unwrap();
    ctx.push_temporary(value, &object.ty);
    ctx.temporaries.last().unwrap().0
}

/// Address of the value `object` evaluates to, for accessing its fields or
/// passing it as `self`.
///
/// Variables and fields give the address where their value lives, through a
/// reference or `Unique` the address it points to. Other values, like the
/// result of a call, are stored in a temporary slot first.
fn object_address<'ctx>(ctx: &mut CodegenContext<'ctx>, object: &Expr, span: &Span) -> PointerValue<'ctx> {
    if let ExprKind::Identifier(name) = &object.kind {
        let address = variable_address(ctx, name, span);
        // A reference to a string or number holds the address of the value. One to a
        // class or enum is followed by `variable_address` already
        if matches!(&object.ty, Type::Ref(inner) if inner.class_name().is_none()) {
            let ptr_ty = ctx.context.ptr_type(AddressSpace::default());
            return ctx.builder.build_load(ptr_ty, address, "referenced").unwrap().into_pointer_value();
        }
        return address;
    }

    let points_elsewhere = matches!(object.ty, Type::Ref(_) | Type::Unique(_) | Type::Shared(_) | Type::Buffer(_));
    if let Some(place) = object.codegen_place(ctx) {
        if points_elsewhere {
            let ptr_ty = ctx.context.ptr_type(AddressSpace::default());
            return ctx.builder.build_load(ptr_ty, place, "object").unwrap().into_pointer_value();
        }
        return place;
    }

    // A temporary like the result of a call, freed when the expression using it ends
    let value = *object.codegen(ctx).unwrap();
    let owns_memory = ctx.owns_memory(&object.ty);
    if points_elsewhere {
        if owns_memory {
            ctx.push_temporary(value, &object.ty);
        }
        return value.into_pointer_value();
    }
    if owns_memory {
        ctx.push_temporary(value, &object.ty);
        return ctx.temporaries.last().unwrap().0;
    }
    let slot = ctx.build_entry_alloca(value.get_type(), "temp_object");
    ctx.builder.build_store(slot, value).unwrap();
    slot
}

/// Address and LLVM type of the field `field` of the class value `object`,
/// or of the tag of an enum value for `tag`.
fn field_address<'ctx>(ctx: &mut CodegenContext<'ctx>, object: &Expr, field: &str, span: &Span) -> (PointerValue<'ctx>, BasicTypeEnum<'ctx>) {
    // `t.0` of a tuple
    let tuple = match &object.ty {
        Type::Ref(inner) | Type::Unique(inner) | Type::Shared(inner) => inner.as_ref().clone(),
        other => other.clone(),
    };
    if let Type::Tuple(items) = &tuple {
        let index: usize = field.parse().expect("sema checked the tuple value");
        let object_ptr = object_address(ctx, object, span);
        let item_ptr = ctx.builder.build_struct_gep(tuple.to_llvm(ctx).into_struct_type(), object_ptr, index as u32, "tuple_item").unwrap();
        return (item_ptr, items[index].to_llvm(ctx));
    }
    let class_name = object.ty.class_name()
        .unwrap_or_else(|| panic!("field access on a value of type '{}'", object.ty));
    let object_ptr = object_address(ctx, object, span);
    let struct_ty = ctx.module.get_struct_type(&class_name).expect("struct not defined");

    if ctx.enums.contains_key(&class_name) {
        if field != "tag" {
            let source = ctx.source.clone();
            CodegenError::UndefinedField { class: class_name, field: field.to_string() }.throw(&source, span)
        }
        let tag_ptr = ctx.builder.build_struct_gep(struct_ty, object_ptr, 0, "tag_ptr").unwrap();
        return (tag_ptr, ctx.context.i32_type().into());
    }

    let class_fields = match ctx.classes.get(&class_name) {
        Some(f) => f.clone(),
        None => {
            let source = ctx.source.clone();
            CodegenError::UndefinedClass(class_name).throw(&source, span)
        }
    };
    let Some((index, (_, field_type))) = class_fields.iter().enumerate().find(|(_, (n, _))| n == field) else {
        let source = ctx.source.clone();
        CodegenError::UndefinedField { class: class_name, field: field.to_string() }.throw(&source, span)
    };
    let field_ptr = ctx.builder.build_struct_gep(struct_ty, object_ptr, index as u32, field).unwrap();
    (field_ptr, *field_type)
}

/// Generates a call of the built-in `Buffer` method `method` on `receiver`.
///
/// `get(i)` and `set(i, value)` check that `i` is below the capacity and stop
/// the program otherwise. `resize(n)` keeps the first elements and leaves
/// new slots uninitialized, like `realloc`.
fn codegen_buffer_method<'ctx>(ctx: &mut CodegenContext<'ctx>, method: &str, receiver: &Expr, args: &[Expr], span: &Span) -> Option<BasicValueEnum<'ctx>> {
    let element = match &receiver.ty {
        Type::Buffer(element) => element.as_ref().clone(),
        Type::Ref(inner) | Type::Unique(inner) | Type::Shared(inner) => match inner.as_ref() {
            Type::Buffer(element) => element.as_ref().clone(),
            other => panic!("'{}' isn't a Buffer", other),
        },
        other => panic!("'{}' isn't a Buffer", other),
    };
    let element_ty = element.to_llvm(ctx);
    let ptr_ty = ctx.context.ptr_type(AddressSpace::default());
    let header = match receiver.ty {
        // Also `self` in a method of an impl for `Buffer<T>`, which is the Buffer's slot
        Type::Buffer(_) => {
            let slot = buffer_slot(ctx, receiver, span);
            ctx.builder.build_load(ptr_ty, slot, "buffer").unwrap().into_pointer_value()
        }
        // A reference, `Shared` or `Unique` points to where the Buffer is
        _ => {
            let address = object_address(ctx, receiver, span);
            ctx.builder.build_load(ptr_ty, address, "buffer").unwrap().into_pointer_value()
        }
    };

    match method {
        "get" | "take" | "set" => {
            let index = args[0].codegen(ctx).unwrap().into_int_value();
            // The value is computed before the check, like any argument
            let value = if method == "set" { Some(*args[1].codegen(ctx).unwrap()) } else { None };
            ctx.build_bounds_check(header, index);
            let data = ctx.buffer_data(header);
            let slot = unsafe { ctx.builder.build_in_bounds_gep(element_ty, data, &[index], "element").unwrap() };
            // An element of no bytes, like `()`, isn't stored anywhere. Reading or
            // writing zero bytes would still count as an access in debug builds
            let empty = ctx.machine.get_target_data().get_store_size(&element_ty) == 0;
            match value {
                Some(_) if empty => None,
                None if method == "take" && empty => Some(element_ty.const_zero()),
                Some(value) => {
                    // The overwritten element is gone, so is the memory it owns
                    ctx.drop_in_place(slot, &element);
                    ctx.builder.build_store(slot, value).unwrap();
                    None
                }
                // The element stays in the Buffer, the caller gets a reference to it
                None if method == "get" => Some(slot.into()),
                // The element moves out, its slot is left empty
                None => Some(ctx.move_out(slot, &element)),
            }
        }
        "capacity" => {
            let capacity_ptr = ctx.buffer_capacity_ptr(header);
            Some(ctx.builder.build_load(ctx.context.i64_type(), capacity_ptr, "capacity").unwrap())
        }
        "resize" => {
            let capacity = args[0].codegen(ctx).unwrap().into_int_value();
            let old_capacity = ctx.builder.build_load(ctx.context.i64_type(), ctx.buffer_capacity_ptr(header), "old_capacity")
                .unwrap().into_int_value();

            // Shrinking frees what the cut off elements own
            if ctx.owns_memory(&element) {
                ctx.build_index_loop(capacity, old_capacity, |i| ctx.drop_in_place(ctx.buffer_slot(header, &element, i), &element));
            }

            let element_size = element_ty.size_of().expect("Buffer element has no size");
            let bytes = ctx.builder.build_int_mul(capacity, element_size, "bytes").unwrap();
            let data = ctx.buffer_data(header);
            let realloc = ctx.libc_function("realloc");
            let resized = ctx.builder.build_call(realloc, &[data.into(), bytes.into()], "resized").unwrap()
                .try_as_basic_value().basic().unwrap().into_pointer_value();
            ctx.builder.build_store(ctx.buffer_data_ptr(header), resized).unwrap();
            ctx.builder.build_store(ctx.buffer_capacity_ptr(header), capacity).unwrap();

            // Growing zeroes the new slots, like a new Buffer
            let grows = ctx.builder.build_int_compare(inkwell::IntPredicate::UGT, capacity, old_capacity, "grows").unwrap();
            let kept = ctx.builder.build_select(grows, old_capacity, capacity, "kept").unwrap().into_int_value();
            let added = ctx.builder.build_int_sub(capacity, kept, "added").unwrap();
            let added_bytes = ctx.builder.build_int_mul(added, element_size, "added_bytes").unwrap();
            let tail = unsafe { ctx.builder.build_in_bounds_gep(element_ty, resized, &[kept], "tail").unwrap() };
            let memset = ctx.libc_function("memset");
            let zero = ctx.context.i32_type().const_zero();
            ctx.builder.build_call(memset, &[tail.into(), zero.into(), added_bytes.into()], "").unwrap();
            None
        }
        other => panic!("Buffer has no method '{}', sema must reject it", other),
    }
}

fn create_printfn<'ctx>(ctx: &CodegenContext<'ctx>) -> FunctionValue<'ctx> {
    let context = ctx.context;
    let i32_type = context.i32_type();
    let str_ptr_type = context.ptr_type(AddressSpace::default());
    // printf has no body here - it's just a prototype so LLVM can typecheck
    // the call; the real definition is resolved against libc at link time.
    let printf_type = i32_type.fn_type(&[str_ptr_type.into()], true);
    ctx.module.add_function("printf", printf_type, Some(Linkage::External))
}

fn printf_format_for(ty: &BasicTypeEnum<'_>) -> &'static str {
    match ty {
        BasicTypeEnum::IntType(int) if int.get_bit_width() == 64 => "%lld",
        BasicTypeEnum::IntType(_)     => "%d",
        BasicTypeEnum::PointerType(_) => "%s",
        BasicTypeEnum::FloatType(_)   => "%f",
        _ => "%d",
    }
}

/// Compares `lhs` and `rhs` of the number or bool type `ty` with the comparison operator `op`.
///
/// Ints compare by their signedness, so `uint8` 200 is greater than 100 but
/// `int8` -56 isn't. Floats use ordered comparisons, which are false if a side is NaN.
/// Builds `lhs && rhs` or `lhs || rhs`. The right side only runs if the left
/// one doesn't decide the result already.
///
/// The right side of `&&` has the names an `is` on the left binds. The `&&`
/// keeps its `is` expressions for its own context, see `keep_is_bindings`.
fn build_logical<'ctx>(ctx: &mut CodegenContext<'ctx>, op: &Token, lhs: &Expr, rhs: &Expr) -> IntValue<'ctx> {
    let function = ctx.builder.get_insert_block().and_then(|b| b.get_parent()).expect("expression outside of a function");
    let and = matches!(op, Token::AndAnd);
    let prev_scope = and.then(|| ctx.scope.clone());
    let is_mark = ctx.pending_is.len();
    ctx.keep_is_bindings = and;
    let lhs_value = lhs.codegen(ctx).unwrap().into_int_value();
    let lhs_bb = ctx.builder.get_insert_block().unwrap();
    let rhs_bb = ctx.context.append_basic_block(function, "logic_rhs");
    let end_bb = ctx.context.append_basic_block(function, "logic_end");

    // `&&` is decided by a false left side, `||` by a true one
    match op {
        Token::AndAnd => ctx.builder.build_conditional_branch(lhs_value, rhs_bb, end_bb),
        _ => ctx.builder.build_conditional_branch(lhs_value, end_bb, rhs_bb),
    }.unwrap();

    ctx.builder.position_at_end(rhs_bb);
    if and {
        bind_is_patterns(ctx, is_mark);
    }
    ctx.keep_is_bindings = and;
    let rhs_value = rhs.codegen(ctx).unwrap().into_int_value();
    if let Some(prev_scope) = prev_scope {
        ctx.scope = prev_scope;
    }
    let rhs_end_bb = ctx.builder.get_insert_block().unwrap();
    ctx.builder.build_unconditional_branch(end_bb).unwrap();

    ctx.builder.position_at_end(end_bb);
    let result = ctx.builder.build_phi(ctx.context.bool_type(), "logic").unwrap();
    result.add_incoming(&[(&lhs_value, lhs_bb), (&rhs_value, rhs_end_bb)]);
    result.as_basic_value().into_int_value()
}

/// The `String` value `expr` gives, for reading it without keeping it. A
/// variable's, field's or array element's string is used as it is, without a
/// copy. Anything else, like the result of a call, is freed when the
/// expression using it ends.
pub fn borrowed_string<'ctx>(ctx: &mut CodegenContext<'ctx>, expr: &Expr) -> StructValue<'ctx> {
    let string_ty = Type::string().to_llvm(ctx);
    let place = match &expr.kind {
        // Also `self` and a `&String`, which hold the string's address
        ExprKind::Identifier(name) => Some(variable_address(ctx, name, &expr.span)),
        ExprKind::FieldAccess { .. } | ExprKind::Index { .. } => expr.codegen_place(ctx),
        _ => None,
    };
    if let Some(place) = place {
        return ctx.builder.build_load(string_ty, place, "string").unwrap().into_struct_value();
    }
    let value = *expr.codegen(ctx).unwrap();
    if matches!(expr.ty, Type::Ref(_)) {
        return ctx.builder.build_load(string_ty, value.into_pointer_value(), "string").unwrap().into_struct_value();
    }
    ctx.push_temporary(value, &Type::string());
    value.into_struct_value()
}

/// The value of type `ty` that `expr` gives, for reading it without taking
/// it: a variable's, field's or element's value as it is, also through a
/// reference or `self`. Anything else, like a call's result, is freed when the
/// expression using it ends.
fn borrowed_value<'ctx>(ctx: &mut CodegenContext<'ctx>, expr: &Expr, ty: &Type) -> BasicValueEnum<'ctx> {
    let llvm_ty = ty.to_llvm(ctx);
    let place = match &expr.kind {
        ExprKind::Identifier(name) => {
            let symbol = ctx.scope.get(name).unwrap_or_else(|| CodegenError::UndefinedVariable(name.clone()).throw(&ctx.source, &expr.span));
            // A variable holding the value itself, else one holding its address like `self` or a `&`
            if symbol.ty == llvm_ty && !matches!(expr.ty, Type::Ref(_)) {
                Some(symbol.ptr)
            } else {
                let ptr_ty = ctx.context.ptr_type(AddressSpace::default());
                Some(ctx.builder.build_load(ptr_ty, symbol.ptr, "referenced").unwrap().into_pointer_value())
            }
        }
        ExprKind::FieldAccess { .. } | ExprKind::Index { .. } => {
            let place = expr.codegen_place(ctx);
            // Through a reference the place holds the address
            match (place, &expr.ty) {
                (Some(place), Type::Ref(_)) => {
                    let ptr_ty = ctx.context.ptr_type(AddressSpace::default());
                    Some(ctx.builder.build_load(ptr_ty, place, "referenced").unwrap().into_pointer_value())
                }
                (place, _) => place,
            }
        }
        _ => None,
    };
    if let Some(place) = place {
        return ctx.builder.build_load(llvm_ty, place, "borrowed").unwrap();
    }
    let value = *expr.codegen(ctx).unwrap();
    if let Type::Ref(_) = expr.ty {
        return ctx.builder.build_load(llvm_ty, value.into_pointer_value(), "borrowed").unwrap();
    }
    if ctx.owns_memory(ty) {
        ctx.push_temporary(value, ty);
    }
    value
}

/// Prints the text of `string`, a `String` value, then `ending`.
fn print_string<'ctx>(ctx: &CodegenContext<'ctx>, string: StructValue<'ctx>, ending: &str) {
    let (bytes, length) = ctx.string_parts(string);
    let format = ctx.builder.build_global_string_ptr(&format!("%.*s{}", ending), "string_format").unwrap();
    let length = ctx.builder.build_int_truncate(length, ctx.context.i32_type(), "length").unwrap();
    ctx.builder.build_call(ctx.libc_function("printf"), &[format.as_pointer_value().into(), length.into(), bytes.into()], "").unwrap();
}

/// The address of the value `expr` gives for comparing it with `==`, through
/// every reference to it. Values like a call's result are freed after the
/// expression.
fn compared_address<'ctx>(ctx: &mut CodegenContext<'ctx>, expr: &Expr) -> PointerValue<'ctx> {
    let ptr_ty = ctx.context.ptr_type(AddressSpace::default());
    let Type::Ref(mut inner) = expr.ty.clone() else {
        let value = borrowed_value(ctx, expr, &expr.ty);
        let slot = ctx.build_entry_alloca(value.get_type(), "compared");
        ctx.builder.build_store(slot, value).unwrap();
        return slot;
    };
    let mut address = expr.codegen(ctx).unwrap().into_pointer_value();
    while let Type::Ref(next) = *inner {
        address = ctx.builder.build_load(ptr_ty, address, "referenced").unwrap().into_pointer_value();
        inner = next;
    }
    address
}

/// Whether the `String`s at the addresses `a` and `b` have the same text, by
/// the `equals` method of the prelude's `String`.
pub fn strings_equal<'ctx>(ctx: &CodegenContext<'ctx>, a: PointerValue<'ctx>, b: PointerValue<'ctx>) -> IntValue<'ctx> {
    let equals = ctx.module.get_function(&function_symbol("String_equals"))
        .expect("the prelude's String has the method equals");
    ctx.builder.build_call(equals, &[a.into(), b.into()], "equal").unwrap()
        .try_as_basic_value().basic().unwrap().into_int_value()
}

pub fn build_comparison<'ctx>(ctx: &CodegenContext<'ctx>, op: &Token, lhs: BasicValueEnum<'ctx>, rhs: BasicValueEnum<'ctx>, ty: &Type) -> IntValue<'ctx> {
    use inkwell::{FloatPredicate, IntPredicate};

    match ty {
        Type::Float { .. } => {
            let predicate = match op {
                Token::EqEq  => FloatPredicate::OEQ,
                // Not equal is also true when a side is NaN
                Token::NotEq => FloatPredicate::UNE,
                Token::Lt    => FloatPredicate::OLT,
                Token::LtEq  => FloatPredicate::OLE,
                Token::Gt    => FloatPredicate::OGT,
                Token::GtEq  => FloatPredicate::OGE,
                other => panic!("'{}' is not a comparison", other),
            };
            ctx.builder.build_float_compare(predicate, lhs.into_float_value(), rhs.into_float_value(), "cmp").unwrap()
        }
        _ => {
            let signed = matches!(ty, Type::Int { signed: true, .. });
            let predicate = match (op, signed) {
                (Token::EqEq, _)      => IntPredicate::EQ,
                (Token::NotEq, _)     => IntPredicate::NE,
                (Token::Lt, true)     => IntPredicate::SLT,
                (Token::Lt, false)    => IntPredicate::ULT,
                (Token::LtEq, true)   => IntPredicate::SLE,
                (Token::LtEq, false)  => IntPredicate::ULE,
                (Token::Gt, true)     => IntPredicate::SGT,
                (Token::Gt, false)    => IntPredicate::UGT,
                (Token::GtEq, true)   => IntPredicate::SGE,
                (Token::GtEq, false)  => IntPredicate::UGE,
                (other, _) => panic!("'{}' is not a comparison", other),
            };
            ctx.builder.build_int_compare(predicate, lhs.into_int_value(), rhs.into_int_value(), "cmp").unwrap()
        }
    }
}

/// Converts `value` from the number or bool type `from` to the number type `to`.
///
/// Ints extend by their signedness and truncate when narrowing, so they wrap.
/// Float to int uses LLVM's saturating conversion: the fraction is cut off,
/// values beyond the target's range become its min or max, and NaN becomes 0.
/// Plain `fptosi`/`fptoui` would give poison for those values instead.
///
/// # Panics
///
/// Panics if `from` or `to` isn't a number type, `from` may also be `bool`.
/// Sema only allows conversions between those.
fn build_conversion<'ctx>(ctx: &CodegenContext<'ctx>, value: BasicValueEnum<'ctx>, from: &Type, to: &Type) -> BasicValueEnum<'ctx> {
    let target = to.to_llvm(ctx);

    // bool is an unsigned one bit int, char an unsigned byte
    let from = match from {
        Type::Bool => &Type::Int { bits: 1, signed: false },
        Type::Char => &Type::Int { bits: 8, signed: false },
        other => other,
    };
    let to = match to {
        Type::Char => &Type::Int { bits: 8, signed: false },
        other => other,
    };

    match (from, to) {
        (Type::Int { bits: from_bits, signed }, Type::Int { bits: to_bits, .. }) => {
            let int = value.into_int_value();
            let target = target.into_int_type();
            if to_bits > from_bits && *signed {
                ctx.builder.build_int_s_extend(int, target, "conv").unwrap().into()
            } else if to_bits > from_bits {
                ctx.builder.build_int_z_extend(int, target, "conv").unwrap().into()
            } else if to_bits < from_bits {
                ctx.builder.build_int_truncate(int, target, "conv").unwrap().into()
            } else {
                // Same width, LLVM ints don't know their signedness
                value
            }
        }
        (Type::Int { signed: true, .. }, Type::Float { .. }) =>
            ctx.builder.build_signed_int_to_float(value.into_int_value(), target.into_float_type(), "conv").unwrap().into(),
        (Type::Int { signed: false, .. }, Type::Float { .. }) =>
            ctx.builder.build_unsigned_int_to_float(value.into_int_value(), target.into_float_type(), "conv").unwrap().into(),
        (Type::Float { .. }, Type::Int { signed, .. }) => {
            let intrinsic = if *signed { "llvm.fptosi.sat" } else { "llvm.fptoui.sat" };
            let float = value.into_float_value();
            let declaration = Intrinsic::find(intrinsic).unwrap()
                .get_declaration(&ctx.module, &[target, float.get_type().into()]).unwrap();
            ctx.builder.build_call(declaration, &[float.into()], "conv").unwrap()
                .try_as_basic_value().basic().unwrap()
        }
        (Type::Float { bits: from_bits }, Type::Float { bits: to_bits }) => {
            let float = value.into_float_value();
            let target = target.into_float_type();
            if to_bits > from_bits {
                ctx.builder.build_float_ext(float, target, "conv").unwrap().into()
            } else if to_bits < from_bits {
                ctx.builder.build_float_trunc(float, target, "conv").unwrap().into()
            } else {
                value
            }
        }
        (from, to) => panic!("no conversion from '{}' to '{}', sema must reject it", from, to),
    }
}

/// Calls `function`, the C function of the `extern func` `mangled`, with
/// `args`. A `&Buffer` is passed as the address of its elements, a `String`
/// as a copy of its text ending in a zero byte, like C strings do. The
/// arguments after the declared ones get C's vararg promotions.
fn codegen_extern_call<'ctx>(
    ctx: &mut CodegenContext<'ctx>,
    function: FunctionValue<'ctx>,
    fn_type: FunctionType<'ctx>,
    mangled: &str,
    args: &[Expr],
) -> Option<BasicValueEnum<'ctx>> {
    let declared: Vec<Type> = ctx.load_func_params(mangled).map(|ps| ps.iter().map(|p| p.ty.clone()).collect()).unwrap_or_default();
    let ptr_ty = ctx.context.ptr_type(AddressSpace::default());
    let mut values: Vec<BasicMetadataValueEnum> = Vec::new();
    // C gets copies of strings with a zero byte at the end, freed after the call
    let mut c_strings = Vec::new();
    // Out-parameters: the slot C writes a pointer into, the `Option` it goes back into, and its type
    let mut out_params = Vec::new();
    let mut text_out_params = Vec::new();
    for (i, arg) in args.iter().enumerate() {
        let value = match declared.get(i) {
            // `&message` for an `&Option<String>`: C gets the address of a null `char *` slot,
            // a text it writes there becomes `Some` of a copy after the call
            Some(Type::Ref(inner)) if ctx.nullable_string(inner) => {
                let option_place = arg.codegen(ctx).unwrap().into_pointer_value();
                let slot = ctx.build_entry_alloca(ptr_ty, "out_text");
                ctx.builder.build_store(slot, ptr_ty.const_null()).unwrap();
                text_out_params.push((slot, option_place, (**inner).clone()));
                slot.into()
            }
            // `&target` for an `&Option<LLVMTargetRef>`: C gets the address of a slot with the
            // pointer in `Some` or null, what it writes there goes back into `target` after the call
            Some(Type::Ref(inner)) if ctx.nullable_handle(inner) => {
                let option_place = arg.codegen(ctx).unwrap().into_pointer_value();
                let option = ctx.builder.build_load(inner.to_llvm(ctx), option_place, "option").unwrap();
                let pointer = ctx.pointer_of_option(option, inner);
                let slot = ctx.build_entry_alloca(ptr_ty, "out");
                ctx.builder.build_store(slot, pointer).unwrap();
                out_params.push((slot, option_place, (**inner).clone()));
                slot.into()
            }
            Some(Type::Ref(_)) => {
                // The address of the variable holding the Buffer, unless it's a reference already
                let slot = if matches!(arg.ty, Type::Ref(_)) {
                    arg.codegen(ctx).unwrap().into_pointer_value()
                } else {
                    arg.codegen_place(ctx).expect("a Buffer passed to a C function is a variable")
                };
                let header = ctx.builder.build_load(ptr_ty, slot, "buffer").unwrap().into_pointer_value();
                ctx.buffer_data(header).into()
            }
            // The address of its first element
            Some(Type::Slice(_)) => {
                let slice = arg.codegen(ctx).unwrap().into_struct_value();
                ctx.builder.build_extract_value(slice, 0, "elements").unwrap()
            }
            // Also through a `&String`
            _ if arg.ty.is_string() || matches!(&arg.ty, Type::Ref(inner) if inner.is_string()) => {
                let string = borrowed_string(ctx, arg);
                let c_string = ctx.c_string(string);
                c_strings.push(c_string);
                c_string.into()
            }
            // The pointer in `Some`, null for `None`
            Some(ty) if ctx.nullable_handle(ty) => {
                let option = *arg.codegen(ctx).unwrap();
                ctx.pointer_of_option(option, ty).into()
            }
            Some(_) => *arg.codegen(ctx).unwrap(),
            None => {
                let value = *arg.codegen(ctx).unwrap();
                let signed = !matches!(arg.ty, Type::Int { signed: false, .. });
                promote_vararg(ctx, value, signed)
            }
        };
        values.push(value.into());
    }
    let address = function.as_global_value().as_pointer_value();
    let result = ctx.builder.build_indirect_call(fn_type, address, &values, "extern").unwrap().try_as_basic_value().basic();
    for (slot, option_place, ty) in out_params {
        let pointer = ctx.builder.build_load(ptr_ty, slot, "written").unwrap().into_pointer_value();
        let option = ctx.option_of_pointer(pointer, &ty);
        ctx.builder.build_store(option_place, option).unwrap();
    }
    // Before the C strings are freed, a text written into an out-parameter can point into one
    for (slot, option_place, ty) in text_out_params {
        ctx.store_c_string_option(slot, option_place, &ty);
    }
    for c_string in c_strings {
        ctx.builder.build_call(ctx.libc_function("free"), &[c_string.into()], "").unwrap();
    }
    result
}

/// Widens `value` the way C varargs like `printf` expect it: integers narrower
/// than 32 bits to `i32`, `float32` to `float64`. Other values stay unchanged.
fn promote_vararg<'ctx>(ctx: &CodegenContext<'ctx>, value: BasicValueEnum<'ctx>, signed: bool) -> BasicValueEnum<'ctx> {
    let i32_type = ctx.context.i32_type();
    match value {
        BasicValueEnum::IntValue(int) if int.get_type().get_bit_width() < 32 => {
            // bool is an i1, sign extending would turn true into -1
            if signed && int.get_type().get_bit_width() > 1 {
                ctx.builder.build_int_s_extend(int, i32_type, "promoted").unwrap().into()
            } else {
                ctx.builder.build_int_z_extend(int, i32_type, "promoted").unwrap().into()
            }
        }
        BasicValueEnum::FloatValue(float) if float.get_type() == ctx.context.f32_type() => {
            ctx.builder.build_float_ext(float, ctx.context.f64_type(), "promoted").unwrap().into()
        }
        other => other,
    }
}

fn create_enum_printer<'ctx>(
    ctx: &mut CodegenContext<'ctx>,
    enum_name: &str,
    printfn: FunctionValue<'ctx>,
) -> FunctionValue<'ctx> {
    let prev_block = ctx.builder.get_insert_block();

    let struct_ty = ctx.module.get_struct_type(enum_name)
        .expect("enum struct not defined");
    let variants: Vec<(String, BasicTypeEnum<'ctx>)> = ctx.enums.get(enum_name)
        .cloned()
        .expect("enum variants missing");

    let void_ty = ctx.context.void_type();
    let ptr_ty = ctx.context.ptr_type(AddressSpace::default());
    let i32_ty = ctx.context.i32_type();

    let fn_ty = void_ty.fn_type(&[ptr_ty.into()], false);
    let function = ctx.module.add_function(&format!("__print_{}", enum_name), fn_ty, None);

    let entry_bb = ctx.context.append_basic_block(function, "entry");
    let exit_bb = ctx.context.append_basic_block(function, "exit");

    ctx.builder.position_at_end(entry_bb);
    let enum_ptr = function.get_nth_param(0).unwrap().into_pointer_value();
    let tag_ptr = ctx.builder.build_struct_gep(struct_ty, enum_ptr, 0, "tag_ptr").unwrap();
    let tag_val = ctx.builder.build_load(i32_ty, tag_ptr, "tag").unwrap().into_int_value();

    let mut cases: Vec<(IntValue<'ctx>, BasicBlock<'ctx>)> = Vec::with_capacity(variants.len());
    let mut variant_bbs: Vec<BasicBlock<'ctx>> = Vec::with_capacity(variants.len());
    for (i, (variant_name, _)) in variants.iter().enumerate() {
        let bb = ctx.context.append_basic_block(function, &format!("v_{}", variant_name));
        cases.push((i32_ty.const_int(i as u64, false), bb));
        variant_bbs.push(bb);
    }
    ctx.builder.build_switch(tag_val, exit_bb, &cases).unwrap();

    let payload_types = ctx.enum_variant_types.get(enum_name).cloned().unwrap_or_default();
    for (i, (bb, (variant_name, payload_ty))) in variant_bbs.iter().zip(variants.iter()).enumerate() {
        ctx.builder.position_at_end(*bb);
        // A variant without payload prints its name
        if payload_types.get(i) == Some(&Type::Void) {
            let fmt_str = ctx.builder.build_global_string_ptr(&format!("{}\n", variant_name), "fmt").unwrap();
            ctx.builder.build_call(printfn, &[fmt_str.as_pointer_value().into()], "printFn").unwrap();
            ctx.builder.build_unconditional_branch(exit_bb).unwrap();
            continue;
        }
        let mut payload_ptr = ctx.builder.build_struct_gep(struct_ty, enum_ptr, 1, "payload_ptr").unwrap();
        let mut payload_ty = *payload_ty;
        // A reference prints the value it points to, like the `&String` of `Option<&String>`
        if let Some(Type::Ref(inner)) = payload_types.get(i) {
            let ptr_ty = ctx.context.ptr_type(AddressSpace::default());
            payload_ptr = ctx.builder.build_load(ptr_ty, payload_ptr, "referenced").unwrap().into_pointer_value();
            payload_ty = inner.to_llvm(ctx);
        }
        let payload_val = ctx.builder.build_load(payload_ty, payload_ptr, "payload").unwrap();
        if payload_types.get(i).is_some_and(|ty| ty.is_string() || matches!(ty, Type::Ref(inner) if inner.is_string())) {
            print_string(ctx, payload_val.into_struct_value(), "\n");
            ctx.builder.build_unconditional_branch(exit_bb).unwrap();
            continue;
        }

        let fmt = printf_format_for(&payload_ty).to_string() + "\n";
        let fmt_str = ctx.builder.build_global_string_ptr(&fmt, "fmt").unwrap();
        // The LLVM type has no signedness, so payloads print as signed
        let payload_val = promote_vararg(ctx, payload_val, true);
        ctx.builder.build_call(
            printfn,
            &[fmt_str.as_pointer_value().into(), payload_val.into()],
            "printFn",
        ).unwrap();
        ctx.builder.build_unconditional_branch(exit_bb).unwrap();
    }

    ctx.builder.position_at_end(exit_bb);
    ctx.builder.build_return(None).unwrap();

    if let Some(prev) = prev_block {
        ctx.builder.position_at_end(prev);
    }
    function
}
