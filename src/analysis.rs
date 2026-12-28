//! An index of every name in a checked program: where it's declared, where
//! it's used and what type it has.
//!
//! Built from the [`CheckedModule`]s by [`Index::build`]. The language server
//! answers hover, go to definition, references, rename, completion and
//! outline requests with it, the linter finds unused and needlessly mutable
//! names with it.

use std::{collections::{HashMap, HashSet}, path::PathBuf};

use crate::{declaration::{Declaration, DeclarationKind, ExternItem, TypeParam, Visibility}, expression::{Block, Expr, ExprKind, MatchArm, Pattern},
    module::{self, ModuleGraph}, param::Param, program::CheckedModule, runtime, span::Span, statement::{Stmt, StmtKind},
    r#type::Type};

/// What a [`Def`] declares.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DefKind {
    Module,
    Function,
    Method,
    Constructor,
    Class,
    Enum,
    Variant,
    Trait,
    Field,
    Param,
    Variable,
    /// Something built into the language, like `print` or `Buffer.get`.
    Builtin,
}

/// A declared name.
#[derive(Debug, Clone)]
pub struct Def {
    pub name: String,
    pub kind: DefKind,
    /// Index into [`Index::files`], `None` for built-ins.
    pub file: Option<usize>,
    /// Position of the name.
    pub span: Span,
    pub ty: Type,
    /// The declaration as code, like `func add(a: int32, b: int32) -> int32`.
    pub signature: String,
    /// The class, enum, trait or impl owner this is a member of.
    pub container: Option<usize>,
    /// The function a parameter or variable is declared in, `None` at the top level.
    pub function: Option<usize>,
    pub public: bool,
    pub mutable: bool,
    /// Whether a method takes `mut &self`.
    pub mut_self: bool,
    /// For each parameter after `self`, whether it's a `mut &`, which may
    /// change the argument it's given.
    pub mut_ref_params: Vec<bool>,
    /// Whether a function of a type takes `self`. Without, it's called like
    /// `Type::function()` instead of on a value.
    pub takes_self: bool,
    /// Whether this is a method of a trait or impl, whose signature is fixed by the trait.
    pub in_trait: bool,
    pub has_body: bool,
    /// Last line of the declaration, for declarations with a body.
    pub end_line: usize,
    /// Last line a parameter or variable can be used on.
    pub scope_end: usize,
    /// Whether this field is also a parameter of the constructor made from the
    /// fields, so the field defaults after it can use it until `scope_end`.
    pub ctor_param: bool,
    pub reads: usize,
    pub writes: usize,
    /// Changes through it that need it to be `mut`, like `p.x = 1` or `v.push(1)`.
    pub mutations: usize,
    /// Whether a reference `&x` to it is taken.
    pub borrowed: bool,
    /// Whether it was only seen in a generic template that's never used, so
    /// sema didn't check it and types are unknown.
    pub unchecked: bool,
    /// The variable a match binding or the value of a `for` loop comes out
    /// of, which is changed when the binding is.
    pub root: Option<usize>,
    /// For a `mut` variable made from a struct in a place, like `mut s = self.span`,
    /// that place as written. The variable is a copy, changing it doesn't change the place.
    pub copy_of: Option<String>,
    /// How many of [`Def::reads`] are only the start of a field being assigned,
    /// like `s` in `s.len = 5`, which don't read its value.
    pub field_writes: usize,
}

/// How a [`Reference`] uses its [`Def`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RefKind {
    Read,
    /// `x = value`
    Write,
}

/// A use of a [`Def`].
#[derive(Debug, Clone)]
pub struct Reference {
    pub file: usize,
    pub span: Span,
    pub def: usize,
    pub kind: RefKind,
}

/// A source file of the program.
pub struct FileInfo {
    pub path: PathBuf,
    pub name: String,
    pub source: String,
    lines: Vec<Vec<char>>,
    /// The modules this file imports with the position of each `import`.
    pub imports: Vec<(String, Span)>,
    /// Where a struct in a variable, field or element is copied, see
    /// [`crate::program::CheckedModule::copies`].
    pub copies: Vec<Span>,
    /// Where a struct is copied at all, see
    /// [`crate::program::CheckedModule::every_copy`].
    pub every_copy: Vec<Span>,
}

impl FileInfo {
    fn new(path: PathBuf, name: String, source: String, imports: Vec<(String, Span)>) -> Self {
        let lines = source.lines().map(|l| l.chars().collect()).collect();
        Self { path, name, source, lines, imports, copies: Vec::new(), every_copy: Vec::new() }
    }

    /// Text of line `line`, empty past the end.
    pub fn line(&self, line: usize) -> &[char] {
        self.lines.get(line).map(Vec::as_slice).unwrap_or(&[])
    }

    /// The `///` comment right above line `line`, without the slashes, one
    /// line of text per comment line. Empty if there's none.
    pub fn doc_comment(&self, line: usize) -> String {
        let mut docs = Vec::new();
        for above in (0..line).rev() {
            let text: String = self.line(above).iter().collect();
            let Some(doc) = text.trim_start().strip_prefix("///") else { break };
            docs.push(doc.strip_prefix(' ').unwrap_or(doc).to_string());
        }
        docs.reverse();
        docs.join("\n")
    }

    /// Position of the whole word `word` at or after `from`, within a few lines.
    /// A name with its module, like `token::TokenKind`, is found where it's
    /// written, usually without it: `TokenKind`.
    fn word_after(&self, from: &Span, word: &str) -> Option<Span> {
        let word: Vec<char> = written_name(word).chars().collect();
        for line in from.line..(from.line + 20).min(self.lines.len()) {
            let start = if line == from.line { from.col } else { 0 };
            let text = self.line(line);
            for col in start..text.len() {
                if is_word_at(text, col, &word) {
                    return Some(Span { line, col, len: word.len() });
                }
            }
        }
        None
    }

    /// Position of the whole word `word` before `before`, within a few lines.
    fn word_before(&self, before: &Span, word: &str) -> Option<Span> {
        let word: Vec<char> = written_name(word).chars().collect();
        for line in (before.line.saturating_sub(5)..=before.line).rev() {
            let text = self.line(line);
            let end = if line == before.line { before.col.min(text.len()) } else { text.len() };
            for col in (0..end).rev() {
                if is_word_at(text, col, &word) {
                    return Some(Span { line, col, len: word.len() });
                }
            }
        }
        None
    }

    /// Whether the word at `span` is `word`.
    fn has_word(&self, span: &Span, word: &str) -> bool {
        self.spelling_at(span, word).is_some()
    }

    /// How `name` is written at `span`: in full, or for a standard library
    /// item like `fs::read`, also only as `read`. That's how it's written in
    /// its own module and after `import std::fs::{read};`.
    fn spelling_at<'n>(&self, span: &Span, name: &'n str) -> Option<&'n str> {
        let short = name.rsplit("::").next().unwrap_or(name);
        [name, short].into_iter().find(|word| {
            let word: Vec<char> = word.chars().collect();
            is_word_at(self.line(span.line), span.col, &word)
        })
    }

    /// Position of the `}` closing the first `{` at or after `from`. Strings
    /// and comments are skipped.
    pub fn closing_brace(&self, from: &Span) -> Option<(usize, usize)> {
        let mut depth = 0usize;
        let mut started = false;
        for line in from.line..self.lines.len() {
            let text = self.line(line);
            let mut col = if line == from.line { from.col } else { 0 };
            let mut in_string = false;
            while col < text.len() {
                let c = text[col];
                if in_string {
                    if c == '"' { in_string = false; }
                } else if c == '"' {
                    in_string = true;
                } else if c == '/' && text.get(col + 1) == Some(&'/') {
                    break;
                } else if c == '{' {
                    depth += 1;
                    started = true;
                } else if c == '}' && started {
                    depth -= 1;
                    if depth == 0 {
                        return Some((line, col));
                    }
                }
                col += 1;
            }
        }
        None
    }
}

/// `name` without the module it's from, `TokenKind` for `token::TokenKind`.
/// An instance's name like `Box<geometry::Point>` stays whole.
pub fn written_name(name: &str) -> &str {
    if name.contains('<') {
        return name;
    }
    name.rsplit("::").next().unwrap_or(name)
}

/// Whether `name` can be written in code. The compiler's own names, like
/// `for$1$value` of a `for` loop or `?? value`, can't, so they're never shown.
fn is_written_name(name: &str) -> bool {
    name.chars().all(|c| c.is_alphanumeric() || c == '_')
}

/// Whether the whole word `word` starts at `col` of `text`.
fn is_word_at(text: &[char], col: usize, word: &[char]) -> bool {
    let is_word_char = |c: &char| c.is_alphanumeric() || *c == '_';
    text.len() >= col + word.len()
        && &text[col..col + word.len()] == word
        && (col == 0 || !is_word_char(&text[col - 1]))
        && text.get(col + word.len()).is_none_or(|c| !is_word_char(c))
}

/// Every declared name of a program and every use of them.
pub struct Index {
    pub files: Vec<FileInfo>,
    pub defs: Vec<Def>,
    pub refs: Vec<Reference>,
    /// Global names like `fn:Point_area` or `class:Point` to their definition.
    by_key: HashMap<String, usize>,
    /// Definitions by the position of their name.
    def_at: HashMap<(usize, usize, usize), usize>,
    /// References by their position.
    ref_at: HashMap<(usize, usize, usize), usize>,
    /// Methods of trait impls by the name of the type they're for.
    impl_methods: HashMap<String, Vec<usize>>,
    /// The extern type each one declared like `extern type IntType: Type` is
    /// a kind of, whose methods it has too.
    handle_bases: HashMap<String, String>,
    /// Keys standing for the definition of another key, with the type the
    /// impl is for: default trait methods copied into impls.
    aliases: Vec<(String, String, String)>,
    /// Names of the classes declared with `struct`, generic ones by their template's name.
    pub structs: HashSet<String>,
    /// The field types of each class and struct by name, to tell about how many
    /// bytes a struct is, see [`Index::size_of`].
    pub struct_fields: HashMap<String, Vec<Type>>,
}

/// The place `expr` reads as written, like `self.span`, or `None` if it isn't
/// a variable or a field of one.
fn place_text(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Identifier(name) => Some(name.clone()),
        ExprKind::FieldAccess { object, field } => Some(format!("{}.{}", place_text(object)?, field)),
        // A struct holding a `Shared` or `String` is copied through the built-in clone
        ExprKind::FunctionCall { receiver: Some(receiver), mangled: Some(mangled), .. } if mangled == crate::sema::COPY =>
            place_text(receiver),
        _ => None,
    }
}

/// The name of a generic's template for one of its instances, like `Box` for
/// `Box<int32>` and `Box_get` for `Box<int32>_get`.
pub fn template_name(name: &str) -> String {
    let mut depth = 0;
    name.chars().filter(|c| {
        match c {
            '<' => depth += 1,
            '>' => depth -= 1,
            _ => return depth == 0,
        }
        false
    }).collect()
}

/// The types of a list like `Dot, Vector<int32>` written between `<` and `>`
/// or `(` and `)`, split at the commas outside of the inner ones.
fn split_type_args(list: &str) -> Vec<&str> {
    let mut items = Vec::new();
    let mut depth = 0;
    let mut start = 0;
    for (i, c) in list.char_indices() {
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                items.push(list[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    let last = list[start..].trim();
    if !last.is_empty() {
        items.push(last);
    }
    items
}

/// `ty` as it's written in code.
pub fn show_type(ty: &Type) -> String {
    match ty {
        Type::Unknown => "?".to_string(),
        Type::Void => "void".to_string(),
        Type::Exit => "exit".to_string(),
        Type::Object(name) | Type::Class(name) | Type::Enum(name) | Type::Param(name) => name.clone(),
        Type::Generic { name, args } => {
            let args: Vec<String> = args.iter().map(show_type).collect();
            format!("{}<{}>", name, args.join(", "))
        }
        Type::Unique(inner) => format!("Unique<{}>", show_type(inner)),
        Type::Shared(inner) => format!("Shared<{}>", show_type(inner)),
        Type::Buffer(inner) => format!("Buffer<{}>", show_type(inner)),
        Type::Array(element, len) => format!("{}[{}]", show_type(element), len),
        Type::Ref(inner) => format!("&{}", show_type(inner)),
        other => other.to_string(),
    }
}

/// The enum variant `variant` with the payload `ty` as it's declared, like
/// `Point`, `Circle => int32` or, with the names of `field_names`,
/// `Rect => { width: int32, height: int32 }`.
pub fn show_variant(variant: &str, ty: &Type, field_names: &[(String, Vec<String>)]) -> String {
    if let Some((_, names)) = field_names.iter().find(|(v, _)| v == variant) {
        let types: Vec<Type> = match ty {
            Type::Tuple(types) if names.len() > 1 => types.clone(),
            other => vec![other.clone()],
        };
        let shown: Vec<String> = names.iter().zip(&types).map(|(n, t)| format!("{}: {}", n, show_type(t))).collect();
        return format!("{} => {{ {} }}", variant, shown.join(", "));
    }
    if *ty == Type::Void { variant.to_string() } else { format!("{} => {}", variant, show_type(ty)) }
}

/// `params` as they're written in a declaration.
fn show_params(params: &[Param]) -> String {
    params.iter().map(|p| {
        let prefix = if p.mutable { "mut " } else { "" };
        if p.name == "self" {
            format!("{}&self", prefix)
        } else {
            format!("{}{}: {}", prefix, p.name, show_type(&p.ty))
        }
    }).collect::<Vec<_>>().join(", ")
}

/// `type_params` as they're written in a declaration, empty if there are none.
fn show_type_params(type_params: &[TypeParam]) -> String {
    let shown: Vec<String> = type_params.iter()
        .filter(|p| !p.is_hidden())
        .map(|p| if p.bounds.is_empty() { p.name.clone() } else { format!("{}: {}", p.name, p.bounds.join(" + ")) })
        .collect();
    if shown.is_empty() { String::new() } else { format!("<{}>", shown.join(", ")) }
}

/// The built-in functions and methods with their signatures.
const BUILTINS: &[(&str, &str, &str)] = &[
    ("builtin:print", "print", "print(value)\n\nPrints a number, bool or String and a newline."),
    ("builtin:unique", "unique", "unique<T>(value: T) -> Unique<T>\n\nMoves the value onto the heap. It's freed when its owner goes out of scope."),
    ("builtin:shared", "shared", "shared<T>(value: T) -> Shared<T>\n\nMoves the value onto the heap. Copies of the Shared use the same value, it's freed when the last one goes out of scope."),
    ("builtin:Buffer", "Buffer", "Buffer<T>(capacity: uint64) -> Buffer<T>\n\nA block of `capacity` elements on the heap."),
    ("fn:Buffer.get", "get", "get(&self, index: uint64) -> T\n\nA copy of the element at `index`. Stops the program if it's out of bounds."),
    ("fn:Buffer.take", "take", "take(mut &self, index: uint64) -> T\n\nMoves the element at `index` out, its slot is left empty. Stops the program if it's out of bounds."),
    ("fn:Buffer.set", "set", "set(mut &self, index: uint64, value: T)\n\nReplaces the element at `index`. Stops the program if it's out of bounds."),
    ("fn:Buffer.capacity", "capacity", "capacity(&self) -> uint64\n\nHow many elements fit into the Buffer."),
    ("fn:Buffer.resize", "resize", "resize(mut &self, capacity: uint64)\n\nGrows or shrinks the Buffer, keeping the elements that still fit."),
    ("fn:Array.len", "len", "len(&self) -> uint64\n\nHow many elements the array has, known while compiling."),
    ("fn:Slice.len", "len", "len(&self) -> uint64\n\nHow many elements the slice looks at."),
];

impl Index {
    /// Whether values of `ty` are of a `struct`, which copies them.
    pub fn is_struct(&self, ty: &Type) -> bool {
        matches!(ty, Type::Class(name) if self.structs.contains(&template_name(name)))
    }

    /// About how many bytes a value of `ty` takes, without the padding between
    /// fields. `None` if that isn't known, like for a type parameter.
    pub fn size_of(&self, ty: &Type) -> Option<usize> {
        self.size_within(ty, 0)
    }

    /// [`Index::size_of`], giving up on types nested deeper than any real one.
    fn size_within(&self, ty: &Type, depth: usize) -> Option<usize> {
        if depth > 64 {
            return None;
        }
        Some(match ty {
            Type::Bool | Type::Char => 1,
            Type::Int { bits, .. } | Type::Float { bits } => (*bits / 8) as usize,
            // Addresses, a `Buffer` and a function value are one too
            Type::Ref(_) | Type::Unique(_) | Type::Shared(_) | Type::Buffer(_) | Type::Handle(_) | Type::Function { .. } => 8,
            Type::Slice(_) => 16,
            Type::Array(element, len) => self.size_within(element, depth + 1)? * *len as usize,
            Type::Tuple(items) => items.iter().map(|t| self.size_within(t, depth + 1)).sum::<Option<usize>>()?,
            Type::Class(name) => self.struct_fields.get(name)?.iter().map(|t| self.size_within(t, depth + 1)).sum::<Option<usize>>()?,
            _ => return None,
        })
    }

    /// Indexes `modules`, the result of checking the modules of `graph`.
    pub fn build(graph: &ModuleGraph, modules: &[CheckedModule]) -> Index {
        let files = graph.modules.iter().map(|m| {
            let imports = m.imports.iter().map(|i| (i.name.clone(), i.span.clone())).collect();
            FileInfo::new(m.path.clone(), m.name.clone(), m.source.clone(), imports)
        }).collect();
        let mut index = Index {
            files,
            defs: Vec::new(),
            refs: Vec::new(),
            by_key: HashMap::new(),
            def_at: HashMap::new(),
            ref_at: HashMap::new(),
            impl_methods: HashMap::new(),
            handle_bases: HashMap::new(),
            aliases: Vec::new(),
            structs: HashSet::new(),
            struct_fields: HashMap::new(),
        };

        for (key, name, signature) in BUILTINS {
            let mut def = Def::new(name, DefKind::Builtin, None, Span { line: 0, col: 0, len: 0 });
            def.signature = signature.to_string();
            def.public = true;
            def.mut_self = signature.contains("mut &self");
            def.takes_self = signature.contains("self");
            let id = index.push_def(def);
            index.by_key.insert(key.to_string(), id);
        }
        for builtin in runtime::builtins().into_iter().filter(|b| !runtime::is_internal(b.name)) {
            // String methods are registered like `String_len`
            let (owner, name) = match builtin.name.split_once('_') {
                Some(("String", method)) => (Some("String"), method),
                _ => (None, builtin.name),
            };
            let params: Vec<String> = builtin.params.iter()
                .map(|(n, ty)| if *n == "self" { "&self".to_string() } else { format!("{}: {}", n, show_type(ty)) })
                .collect();
            let ret = if builtin.ret == Type::Void { String::new() } else { format!(" -> {}", show_type(&builtin.ret)) };
            let mut def = Def::new(name, DefKind::Builtin, None, Span { line: 0, col: 0, len: 0 });
            def.signature = format!("{}({}){}\n\n{}", name, params.join(", "), ret, builtin.doc);
            def.ty = builtin.ret.clone();
            def.public = true;
            let id = index.push_def(def);
            index.by_key.insert(format!("fn:{}", builtin.name), id);
            if let Some(owner) = owner {
                index.impl_methods.entry(owner.to_string()).or_default().push(id);
            }
        }

        for file in 0..index.files.len() {
            let name = index.files[file].name.clone();
            let mut def = Def::new(&name, DefKind::Module, Some(file), Span { line: 0, col: 0, len: 0 });
            def.signature = format!("module {}", name);
            def.public = true;
            def.end_line = index.files[file].lines.len();
            let id = index.push_def(def);
            index.by_key.insert(format!("module:{}", name), id);
        }

        // Declarations first, so uses in earlier modules and earlier lines find them
        let file_of = |path: &PathBuf| graph.modules.iter().position(|m| &m.path == path);
        for module in modules {
            let Some(file) = file_of(&module.path) else { continue };
            for stmt in &module.stmts[..module.own_stmts] {
                if let StmtKind::Declaration(decl) = &stmt.kind {
                    index.declare(file, decl, None);
                }
            }
        }
        for (key, target, owner) in std::mem::take(&mut index.aliases) {
            if let Some(def) = index.key(&target) {
                index.by_key.insert(key, def);
                index.impl_methods.entry(owner).or_default().push(def);
            }
        }

        for module in modules {
            let Some(file) = file_of(&module.path) else { continue };
            index.files[file].copies = module.copies.clone();
            index.files[file].every_copy = module.every_copy.clone();
            for (name, span) in index.files[file].imports.clone() {
                if let Some(&module_def) = index.by_key.get(&format!("module:{}", name)) {
                    index.add_ref(file, span, module_def, RefKind::Read);
                }
            }

            let mut walker = Walker::new(&mut index, file, module.checked);
            for stmt in &module.stmts[..module.own_stmts] {
                walker.stmt(stmt);
            }
            walker.close_top_level();

            // Instances of generics are checked copies of templates in the file declaring them
            for stmt in &module.stmts[module.own_stmts..] {
                let StmtKind::Declaration(decl) = &stmt.kind else { continue };
                let Some(template) = index.template_of(decl) else { continue };
                let Some(template_file) = index.defs[template].file else { continue };
                index.defs[template].unchecked = false;
                let mut walker = Walker::new(&mut index, template_file, true);
                walker.decl(decl);
            }
        }
        index
    }

    fn push_def(&mut self, def: Def) -> usize {
        let id = self.defs.len();
        if let Some(file) = def.file {
            self.def_at.insert((file, def.span.line, def.span.col), id);
        }
        self.defs.push(def);
        id
    }

    /// The definition with the name at `span` of `file`, creating it with
    /// `make` the first time. Templates and their instances share definitions.
    fn def_at_or(&mut self, file: usize, span: &Span, make: impl FnOnce() -> Def) -> usize {
        match self.def_at.get(&(file, span.line, span.col)) {
            Some(&id) => id,
            None => self.push_def(make()),
        }
    }

    /// Records a use of `def` at `span`. A position is only counted once, even
    /// if a template and its instances use it.
    fn add_ref(&mut self, file: usize, span: Span, def: usize, kind: RefKind) {
        let key = (file, span.line, span.col);
        if let Some(&existing) = self.ref_at.get(&key) {
            // `i -= 1` is `i = i - 1`, both `i` at the same place: the read is
            // recorded first, the write must still count
            let reference = &mut self.refs[existing];
            if reference.def == def && reference.kind == RefKind::Read && kind == RefKind::Write {
                reference.kind = RefKind::Write;
                self.defs[def].writes += 1;
            }
            return;
        }
        if self.def_at.get(&key) == Some(&def) {
            return;
        }
        match kind {
            RefKind::Read => self.defs[def].reads += 1,
            RefKind::Write => self.defs[def].writes += 1,
        }
        self.ref_at.insert(key, self.refs.len());
        self.refs.push(Reference { file, span, def, kind });
    }

    pub fn key(&self, key: &str) -> Option<usize> {
        self.by_key.get(key).copied()
    }

    /// The class or enum the written name `name` means in `file`: one with
    /// exactly that name, or one of a module it sees, which has the module's
    /// name, like `token::TokenKind` for `TokenKind`.
    pub fn type_named(&self, file: usize, name: &str) -> Option<usize> {
        self.key(&format!("enum:{}", name)).or_else(|| self.key(&format!("class:{}", name))).or_else(|| {
            let suffix = format!("::{}", name);
            self.globals_for(file).into_iter()
                .find(|&d| matches!(self.defs[d].kind, DefKind::Class | DefKind::Enum) && self.defs[d].name.ends_with(&suffix))
        })
    }

    /// The definition a doc link like [`Lexer`] or [`Lexer::next`] names, if
    /// `line`, `col` of `file` is inside one in a `///` comment.
    pub fn doc_link_at(&self, file: usize, line: usize, col: usize) -> Option<usize> {
        let text = self.files[file].line(line);
        let start = text.iter().position(|c| !c.is_whitespace())?;
        if !text[start..].starts_with(&['/', '/', '/']) {
            return None;
        }
        // From the [` before the position to the first `] after that
        let open = (0..=col.min(text.len().saturating_sub(1))).rev().find(|&i| text[i..].starts_with(&['[', '`']))?;
        let close = (open + 2..text.len()).find(|&i| text[i..].starts_with(&['`', ']']))?;
        if col > close + 1 {
            return None;
        }
        let path: String = text[open + 2..close].iter().collect();
        let path = path.trim().trim_end_matches("()");
        self.item_named(file, path).or_else(|| self.module_named(path))
    }

    /// The module `path` names, like `std::default`, or `default` for it if
    /// no module is named exactly so.
    fn module_named(&self, path: &str) -> Option<usize> {
        let suffix = format!("::{}", path);
        self.key(&format!("module:{}", path))
            .or_else(|| self.defs.iter().position(|d| d.kind == DefKind::Module && d.name.ends_with(&suffix)))
    }

    /// The item `path` names in `file`: a top-level one like `Lexer`, a member
    /// of a type or trait like `Lexer::next`, or one of a module like `token::Token`.
    fn item_named(&self, file: usize, path: &str) -> Option<usize> {
        // The name a definition is written with, `next` for a method `Lexer.next`
        let plain = |d: usize| {
            let name = self.defs[d].name.as_str();
            let name = name.split('@').next().unwrap_or(name);
            name.rsplit("::").next().unwrap_or(name).rsplit('.').next().unwrap_or(name).to_string()
        };
        let top_level = |d: usize| matches!(self.defs[d].kind, DefKind::Function | DefKind::Class | DefKind::Enum | DefKind::Trait);
        let Some((owner, member)) = path.rsplit_once("::") else {
            // What the file sees first, then anything of the program with that name
            return self.globals_for(file).into_iter().find(|&d| top_level(d) && plain(d) == path)
                .or_else(|| (0..self.defs.len()).find(|&d| top_level(d) && self.defs[d].file.is_some() && plain(d) == path))
                // Part of the language, like `Buffer` or `print`: shown on hover, nowhere to go to
                .or_else(|| self.key(&format!("builtin:{}", path)));
        };
        // The type the file sees first, like the `Vector` it imports over another one
        let owner_def = self.item_named(file, owner).filter(|&d| matches!(self.defs[d].kind, DefKind::Class | DefKind::Enum | DefKind::Trait))
            .or_else(|| self.type_named(file, owner))
            .or_else(|| self.key(&format!("trait:{}", owner)));
        if let Some(owner_def) = owner_def {
            return (0..self.defs.len()).find(|&d| self.defs[d].container == Some(owner_def) && plain(d) == member);
        }
        // A module's item: `owner` is the module, like `token` or `std::path`. One
        // named exactly so first, then one ending so, like `std::vector` for `vector`
        let module = owner.rsplit("::").next().unwrap_or(owner);
        let in_module = |exact: bool| (0..self.defs.len()).find(|&d| top_level(d) && plain(d) == member
            && self.defs[d].file.is_some_and(|f| if exact { self.files[f].name == owner } else { self.files[f].name.rsplit("::").next() == Some(module) }));
        in_module(true).or_else(|| in_module(false))
    }

    /// The template definition of the instance `decl` of a generic.
    fn template_of(&self, decl: &Declaration) -> Option<usize> {
        match &decl.kind {
            DeclarationKind::Function { name, .. } => self.key(&format!("fn:{}", template_name(name))),
            DeclarationKind::Class { name, .. } => self.key(&format!("class:{}", template_name(name))),
            DeclarationKind::Enum { name, .. } => self.key(&format!("enum:{}", template_name(name))),
            _ => None,
        }
    }

    /// Adds the definitions of `decl` and its members. `container` is the
    /// class, trait or impl it's declared in.
    fn declare(&mut self, file: usize, decl: &Declaration, container: Option<(usize, String, Option<String>)>) {
        let public = matches!(decl.visibility, Visibility::Public);
        match &decl.kind {
            DeclarationKind::Function { name, type_params, params, body, return_type, visibility, .. } => {
                let (kind, key, span) = match &container {
                    Some((_, class, None)) if class == name =>
                        (DefKind::Constructor, format!("fn:{}", class), Span { len: "Constructor".len(), ..decl.span.clone() }),
                    Some((_, owner, None)) =>
                        (DefKind::Method, format!("fn:{}_{}", owner, name), self.name_after(file, &decl.span, name)),
                    Some((_, owner, Some(trait_name))) if owner.is_empty() =>
                        (DefKind::Method, format!("traitfn:{}.{}", trait_name, name), self.name_after(file, &decl.span, name)),
                    Some((_, owner, Some(trait_name))) =>
                        (DefKind::Method, format!("fn:{}_{}_{}", owner, trait_name, name), self.name_after(file, &decl.span, name)),
                    None => (DefKind::Function, format!("fn:{}", name), self.name_after(file, &decl.span, name)),
                };

                let ret = return_type.as_ref()
                    .filter(|t| **t != Type::Void && kind != DefKind::Constructor)
                    .map(|t| format!(" -> {}", show_type(t)))
                    .unwrap_or_default();
                let shown_params = show_params(params);
                let signature = match (&kind, &container) {
                    (DefKind::Constructor, _) => format!("constructor {}({})", name, shown_params),
                    (DefKind::Method, Some((_, owner, trait_name))) => {
                        let owner = match trait_name {
                            Some(t) if owner.is_empty() => t.clone(),
                            _ => owner.clone(),
                        };
                        let vis = if matches!(visibility, Visibility::Public) { "pub " } else { "" };
                        format!("{}func {}.{}{}({}){}", vis, owner, name, show_type_params(type_params), shown_params, ret)
                    }
                    _ => {
                        let vis = if public { "pub " } else { "" };
                        format!("{}func {}{}({}){}", vis, name, show_type_params(type_params), shown_params, ret)
                    }
                };

                let mut def = Def::new(name, kind, Some(file), span);
                def.signature = signature;
                def.ty = return_type.clone().unwrap_or(Type::Void);
                def.container = container.as_ref().map(|(id, _, _)| *id);
                def.public = matches!(visibility, Visibility::Public) || public || kind == DefKind::Constructor;
                def.mut_self = params.iter().any(|p| p.name == "self" && p.mutable);
                def.mut_ref_params = params.iter().filter(|p| p.name != "self")
                    .map(|p| p.mutable && matches!(p.ty, Type::Ref(_))).collect();
                def.takes_self = params.iter().any(|p| p.name == "self");
                def.in_trait = matches!(&container, Some((_, _, Some(_))));
                def.has_body = body.is_some();
                def.end_line = self.files[file].closing_brace(&def.span).map(|(l, _)| l).unwrap_or(def.span.line);
                let id = self.push_def(def);
                self.by_key.insert(key, id);
                if let Some((_, owner, Some(_))) = &container {
                    if !owner.is_empty() {
                        self.impl_methods.entry(owner.clone()).or_default().push(id);
                    }
                }
            }
            DeclarationKind::Class { name, type_params, fields, methods, is_struct } => {
                let span = self.name_after(file, &decl.span, name);
                let mut def = Def::new(name, DefKind::Class, Some(file), span);
                let shown_fields: Vec<String> = fields.iter()
                    .map(|f| format!("    {}{}: {}", if matches!(f.visibility, Visibility::Public) { "pub " } else { "" }, f.name, show_type(&f.ty)))
                    .collect();
                let keyword = if *is_struct { "struct" } else { "class" };
                def.signature = format!("{}{} {}{} {{\n{}\n}}", if public { "pub " } else { "" }, keyword, name, show_type_params(type_params), shown_fields.join("\n"));
                def.ty = Type::Class(name.clone());
                def.public = public;
                def.end_line = self.files[file].closing_brace(&def.span).map(|(l, _)| l).unwrap_or(def.span.line);
                let class = self.push_def(def);
                self.by_key.insert(format!("class:{}", name), class);
                if *is_struct {
                    self.structs.insert(template_name(name));
                }
                self.struct_fields.insert(name.clone(), fields.iter().map(|f| f.ty.clone()).collect());

                for field in fields {
                    let span = self.files[file].word_before(&field.ty_span, &field.name).unwrap_or(field.ty_span.clone());
                    let mut def = Def::new(&field.name, DefKind::Field, Some(file), span);
                    def.signature = format!("{}.{}: {}", name, field.name, show_type(&field.ty));
                    def.ty = field.ty.clone();
                    def.container = Some(class);
                    def.public = matches!(field.visibility, Visibility::Public);
                    let id = self.push_def(def);
                    self.by_key.insert(format!("field:{}.{}", name, field.name), id);
                }
                for method in methods {
                    self.declare(file, method, Some((class, name.clone(), None)));
                }
            }
            DeclarationKind::Enum { name, type_params, fields, field_names, methods } => {
                let span = self.name_after(file, &decl.span, name);
                let mut def = Def::new(name, DefKind::Enum, Some(file), span);
                let variants: Vec<String> = fields.iter()
                    .map(|(v, _, ty, _)| format!("    {}", show_variant(v, ty, field_names)))
                    .collect();
                def.signature = format!("{}enum {}{} {{\n{}\n}}", if public { "pub " } else { "" }, name, show_type_params(type_params), variants.join(",\n"));
                def.ty = Type::Enum(name.clone());
                def.public = public;
                def.end_line = self.files[file].closing_brace(&def.span).map(|(l, _)| l).unwrap_or(def.span.line);
                let enum_def = self.push_def(def);
                self.by_key.insert(format!("enum:{}", name), enum_def);

                for (variant, _, ty, ty_span) in fields {
                    // A variant without payload has the span of its name
                    let span = if *ty == Type::Void {
                        ty_span.clone()
                    } else {
                        self.files[file].word_before(ty_span, variant).unwrap_or(ty_span.clone())
                    };
                    let mut def = Def::new(variant, DefKind::Variant, Some(file), span);
                    def.signature = format!("{}::{}", name, show_variant(variant, ty, field_names));
                    def.ty = ty.clone();
                    def.container = Some(enum_def);
                    def.public = true;
                    let id = self.push_def(def);
                    self.by_key.insert(format!("variant:{}::{}", name, variant), id);
                }
                for method in methods {
                    self.declare(file, method, Some((enum_def, name.clone(), None)));
                }
            }
            DeclarationKind::Trait { name, methods, .. } => {
                let span = self.name_after(file, &decl.span, name);
                let mut def = Def::new(name, DefKind::Trait, Some(file), span);
                def.public = public;
                def.end_line = self.files[file].closing_brace(&def.span).map(|(l, _)| l).unwrap_or(def.span.line);
                let trait_def = self.push_def(def);
                self.by_key.insert(format!("trait:{}", name), trait_def);
                for method in methods {
                    self.declare(file, method, Some((trait_def, String::new(), Some(name.clone()))));
                }
                let shown: Vec<String> = self.defs.iter()
                    .filter(|d| d.container == Some(trait_def))
                    .map(|d| format!("    {}", d.signature.replacen(&format!("{}.", name), "", 1)))
                    .collect();
                self.defs[trait_def].signature = format!("{}trait {} {{\n{}\n}}", if public { "pub " } else { "" }, name, shown.join("\n"));
            }
            DeclarationKind::Impl { trait_name, target, methods, .. } => {
                let owner = template_name(&target.owner_name().unwrap_or_else(|| show_type(target)));
                let class = self.key(&format!("class:{}", owner)).or_else(|| self.key(&format!("enum:{}", owner)));
                for method in methods {
                    let DeclarationKind::Function { name, .. } = &method.kind else { continue };
                    if self.written_in(file, &decl.span, method, name) {
                        self.declare(file, method, Some((class.unwrap_or(usize::MAX), owner.clone(), Some(trait_name.clone()))));
                    } else {
                        // A default method copied from the trait, the trait's definition stands for it
                        self.aliases.push((format!("fn:{}_{}_{}", owner, trait_name, name), format!("traitfn:{}.{}", trait_name, name), owner.clone()));
                    }
                }
                // Impls for built-in types have no definition to be a member of
                if class.is_none() {
                    for def in self.defs.iter_mut().filter(|d| d.container == Some(usize::MAX)) {
                        def.container = None;
                    }
                }
            }
            // An extern type is found like a class, its methods are its members
            DeclarationKind::Extern(ExternItem::Type { name, base, methods }) => {
                let span = self.name_after(file, &decl.span, name);
                let mut def = Def::new(name, DefKind::Class, Some(file), span);
                let kind_of = base.as_ref().map(|b| format!(": {}", b)).unwrap_or_default();
                def.signature = format!("{}extern type {}{}", if public { "pub " } else { "" }, name, kind_of);
                if let Some(base) = base {
                    self.handle_bases.insert(name.clone(), base.clone());
                }
                def.ty = Type::Handle(name.clone());
                def.public = public;
                def.end_line = self.files[file].closing_brace(&def.span).map(|(l, _)| l).unwrap_or(def.span.line);
                let type_def = self.push_def(def);
                self.by_key.insert(format!("class:{}", name), type_def);
                for method in methods {
                    self.declare(file, method, Some((type_def, name.clone(), None)));
                }
            }
            DeclarationKind::Extern(ExternItem::Link(_)) => {}
        }
    }

    /// Whether the method `method` named `name` is written inside the block
    /// starting at `block` of `file`, unlike the default methods sema copies
    /// from a trait into an impl.
    fn written_in(&self, file: usize, block: &Span, method: &Declaration, name: &str) -> bool {
        let Some((end_line, end_col)) = self.files[file].closing_brace(block) else { return false };
        let span = &method.span;
        let inside = (span.line, span.col) > (block.line, block.col) && (span.line, span.col) < (end_line, end_col);
        inside && self.files[file].has_word(&self.name_after(file, span, name), name)
    }

    /// Position of the declared name `name` after the keyword at `keyword`.
    fn name_after(&self, file: usize, keyword: &Span, name: &str) -> Span {
        let after_keyword = Span { col: keyword.col + 1, ..keyword.clone() };
        self.files[file].word_after(&after_keyword, name).unwrap_or(keyword.clone())
    }

    /// The file at `path`.
    pub fn file_index(&self, path: &PathBuf) -> Option<usize> {
        self.files.iter().position(|f| &f.path == path)
    }

    /// The definition whose name or a use of it is at `line`, `col` of `file`.
    pub fn def_at_position(&self, file: usize, line: usize, col: usize) -> Option<usize> {
        let contains = |span: &Span| span.line == line && col >= span.col && col <= span.col + span.len;
        self.refs.iter()
            .find(|r| r.file == file && contains(&r.span))
            .map(|r| r.def)
            .or_else(|| self.defs.iter().position(|d| d.file == Some(file) && d.kind != DefKind::Module && contains(&d.span)))
    }

    /// Whether the use of a struct variable at the position copies it, `None`
    /// if there's no use of one there. Using it as a value moves it at its
    /// last use, a `&` or a method call lends it, those aren't copies.
    pub fn copies_at(&self, file: usize, line: usize, col: usize) -> Option<bool> {
        let contains = |span: &Span| span.line == line && col >= span.col && col <= span.col + span.len;
        let use_ = self.refs.iter().find(|r| r.file == file && contains(&r.span))?;
        let def = &self.defs[use_.def];
        // A `&` to a struct is copied where a struct is taken, otherwise it's only a reference
        let (ty, reference) = match &def.ty {
            Type::Ref(inner) => (&**inner, true),
            ty => (ty, false),
        };
        if !matches!(def.kind, DefKind::Variable | DefKind::Param) || !(self.is_struct(ty) || ty.is_string()) {
            return None;
        }
        let copied = self.files[file].every_copy.iter().any(|c| c.line == use_.span.line && c.col == use_.span.col);
        (copied || !reference).then_some(copied)
    }

    /// Every position of `def`'s name: its declaration first, then its uses.
    pub fn occurrences(&self, def: usize) -> Vec<(usize, Span)> {
        let mut found = Vec::new();
        if let Some(file) = self.defs[def].file {
            if self.defs[def].kind != DefKind::Module {
                found.push((file, self.defs[def].span.clone()));
            }
        }
        found.extend(self.refs.iter().filter(|r| r.def == def).map(|r| (r.file, r.span.clone())));
        found
    }

    /// Markdown describing `def`, for hovering over it.
    /// The `///` comment above the declaration of `def`, empty if there's none.
    pub fn docs(&self, def: usize) -> String {
        let d = &self.defs[def];
        match (d.kind, d.file) {
            // A parameter's line usually is its function's, it would get the function's comment
            (DefKind::Variable | DefKind::Param, _) | (_, None) => String::new(),
            (_, Some(file)) => self.files[file].doc_comment(d.span.line),
        }
    }

    pub fn describe(&self, def: usize) -> String {
        let d = &self.defs[def];
        let code = match d.kind {
            DefKind::Variable => format!("{} {}: {}", if d.mutable { "mut" } else { "let" }, d.name, show_type(&d.ty)),
            DefKind::Param if d.name == "self" => format!("self: {}", show_type(&d.ty)),
            DefKind::Param => format!("{}{}: {}", if d.mutable { "mut " } else { "" }, d.name, show_type(&d.ty)),
            DefKind::Builtin => {
                let (code, docs) = d.signature.split_once("\n\n").unwrap_or((&d.signature, ""));
                return format!("```lava\n{}\n```\n\n{}\n\n*built in*", code, docs);
            }
            _ => d.signature.clone(),
        };
        let code = self.written(&code);
        let place = match d.kind {
            DefKind::Variable | DefKind::Param => "",
            _ => d.file.map(|f| self.files[f].name.as_str()).unwrap_or(""),
        };
        let docs = self.docs(def);
        let mut text = format!("```lava\n{}\n```", code);
        if !docs.is_empty() {
            text += &format!("\n\n{}", docs);
        }
        // Copy hints only mark copies that matter, this says what an unmarked use does
        if matches!(d.kind, DefKind::Variable | DefKind::Param) && self.is_struct(&d.ty) {
            text += &format!("\n\n*`{}` is a struct: copied where it's used again later, moved at its last use*",
                self.written(&show_type(&d.ty)));
        } else if matches!(d.kind, DefKind::Variable | DefKind::Param) && d.ty.is_string() {
            text += "\n\n*copied where it's used again later, sharing its bytes, moved at its last use*";
        }
        if !place.is_empty() {
            text += &format!("\n\n*in module `{}`*", place);
        }
        text
    }

    /// `code` like it's written, without the modules names are from:
    /// `func Parser.parse(mut &self) -> Vector<Statement>` for
    /// `func parser::Parser.parse(mut &self) -> vector::Vector<statement::Statement>`.
    /// Only module names are left out, `Kind::Round` stays as it is.
    pub fn written(&self, code: &str) -> String {
        let modules: HashSet<&str> = self.files.iter()
            .map(|f| f.name.strip_prefix("std::").unwrap_or(&f.name))
            .collect();
        let chars: Vec<char> = code.chars().collect();
        let mut written = String::new();
        let mut i = 0;
        while i < chars.len() {
            let is_word = |c: char| c.is_alphanumeric() || c == '_';
            // A whole word directly followed by `::`
            if is_word(chars[i]) && (i == 0 || !is_word(chars[i - 1])) {
                let end = (i..chars.len()).find(|&j| !is_word(chars[j])).unwrap_or(chars.len());
                let word: String = chars[i..end].iter().collect();
                let qualifies = chars.get(end) == Some(&':') && chars.get(end + 1) == Some(&':');
                if qualifies && modules.contains(word.as_str()) {
                    i = end + 2;
                    continue;
                }
                written.push_str(&word);
                i = end;
                continue;
            }
            written.push(chars[i]);
            i += 1;
        }
        written
    }

    /// The fields and methods of the class or enum `type_name`, including
    /// those of its trait impls.
    pub fn members(&self, type_name: &str) -> Vec<usize> {
        let name = template_name(type_name);
        let owner = self.key(&format!("class:{}", name)).or_else(|| self.key(&format!("enum:{}", name)));
        let mut members: Vec<usize> = match owner {
            Some(owner) => (0..self.defs.len())
                .filter(|&i| self.defs[i].container == Some(owner) && self.defs[i].kind != DefKind::Constructor)
                .collect(),
            None => Vec::new(),
        };
        for &method in self.impl_methods.get(&name).into_iter().flatten() {
            if !members.contains(&method) {
                members.push(method);
            }
        }
        if name == "Buffer" {
            members.extend(["get", "set", "capacity", "resize"].iter().filter_map(|m| self.key(&format!("fn:Buffer.{}", m))));
        }
        // Arrays and slices only have their built-in `len`
        if name == "Array" || name == "Slice" {
            members.extend(self.key(&format!("fn:{}.len", name)));
        }
        // An extern type has the methods of the one it's a kind of, unless it has its own
        let mut base = self.handle_bases.get(&name);
        for _ in 0..64 {
            let Some(current) = base else { break };
            let owner = self.key(&format!("class:{}", current));
            for i in (0..self.defs.len()).filter(|&i| owner.is_some() && self.defs[i].container == owner) {
                if !members.iter().any(|&m| self.defs[m].name == self.defs[i].name) {
                    members.push(i);
                }
            }
            base = self.handle_bases.get(current);
        }
        members
    }

    /// What a `for` loop over a `ty` gives as written in the code, like `&T` for a
    /// `VectorIter<T>`: the value in the `Option` its `next` returns, or that of
    /// the iterator its `iter` returns.
    pub fn item_type(&self, ty: &Type) -> Type {
        let mut ty = ty.clone();
        for _ in 0..2 {
            let name = match &ty {
                Type::Ref(inner) => match inner.as_ref() {
                    Type::Generic { name, .. } => name.clone(),
                    inner => inner.class_name().unwrap_or_default(),
                },
                Type::Generic { name, .. } => name.clone(),
                other => other.class_name().unwrap_or_default(),
            };
            let method = |method: &str| self.members(&name).into_iter()
                .find(|&m| self.defs[m].kind == DefKind::Method && self.defs[m].name == method && self.defs[m].has_body);
            if let Some(next) = method("next") {
                return match &self.defs[next].ty {
                    Type::Generic { name, args } if template_name(name).ends_with("Option") && args.len() == 1 => args[0].clone(),
                    _ => Type::Unknown,
                };
            }
            match method("iter") {
                Some(iter) => ty = self.defs[iter].ty.clone(),
                None => break,
            }
        }
        Type::Unknown
    }

    /// The innermost function or method of `file` whose body contains `line`.
    pub fn function_at(&self, file: usize, line: usize) -> Option<usize> {
        (0..self.defs.len())
            .filter(|&i| {
                let d = &self.defs[i];
                d.file == Some(file)
                    && matches!(d.kind, DefKind::Function | DefKind::Method | DefKind::Constructor)
                    && d.has_body && d.span.line <= line && line <= d.end_line
            })
            .max_by_key(|&i| self.defs[i].span.line)
    }

    /// The parameters and variables usable at `line` of `file`.
    pub fn locals_at(&self, file: usize, line: usize) -> Vec<usize> {
        let function = self.function_at(file, line);
        // Field defaults are outside of any body but run in the constructor, so they see its
        // parameters. Those of the constructor made from the fields are the fields themselves
        let ctor_param = |d: &Def| function.is_none() && match d.kind {
            DefKind::Param => d.function.is_some_and(|f| self.defs[f].kind == DefKind::Constructor),
            DefKind::Field => d.ctor_param,
            _ => false,
        };
        (0..self.defs.len())
            .filter(|&i| {
                let d = &self.defs[i];
                (matches!(d.kind, DefKind::Param | DefKind::Variable) && d.function == function || ctor_param(d))
                    && d.file == Some(file)
                    && d.span.line <= line && line <= d.scope_end
                    // Made by the parser, like the iterator of a `for` loop
                    && !d.name.contains('$')
            })
            .collect()
    }

    /// The definitions usable from anywhere in `file`: its own top-level
    /// declarations and the public ones of the modules it imports.
    pub fn globals_for(&self, file: usize) -> Vec<usize> {
        // The prelude counts as imported everywhere
        let imported: Vec<usize> = self.files[file].imports.iter()
            .filter_map(|(name, _)| self.files.iter().position(|f| &f.name == name))
            .chain(self.files.iter().position(|f| f.path == module::prelude_path()))
            .collect();
        (0..self.defs.len())
            .filter(|&i| {
                let d = &self.defs[i];
                let top_level = matches!(d.kind, DefKind::Function | DefKind::Class | DefKind::Enum | DefKind::Trait);
                match d.file {
                    Some(f) if top_level => f == file || (imported.contains(&f) && d.public),
                    Some(_) => d.kind == DefKind::Module && imported.contains(&d.file.unwrap()),
                    None => !d.name.is_empty() && !matches!(d.name.as_str(), "get" | "take" | "set" | "capacity" | "resize"),
                }
            })
            .collect()
    }
}

impl Def {
    fn new(name: &str, kind: DefKind, file: Option<usize>, span: Span) -> Self {
        Def {
            name: name.to_string(),
            kind,
            file,
            span: span.clone(),
            ty: Type::Unknown,
            signature: String::new(),
            container: None,
            function: None,
            public: false,
            mutable: false,
            mut_self: false,
            mut_ref_params: Vec::new(),
            takes_self: false,
            in_trait: false,
            has_body: false,
            end_line: span.line,
            scope_end: usize::MAX,
            ctor_param: false,
            reads: 0,
            writes: 0,
            mutations: 0,
            borrowed: false,
            unchecked: false,
            root: None,
            copy_of: None,
            field_writes: 0,
        }
    }
}

/// Walks the statements of one file, resolving every name to its definition.
struct Walker<'a> {
    index: &'a mut Index,
    file: usize,
    /// Parameters and variables by name, the innermost scope last.
    scopes: Vec<HashMap<String, usize>>,
    /// The class or type whose methods are walked, for `self`.
    class: Option<String>,
    /// The function whose body is walked.
    function: Option<usize>,
    /// Whether the walked code was checked by sema, so it has types. Generic
    /// templates aren't, only their instances.
    checked: bool,
    /// Last line of the body of the `if` or `while` whose condition is walked,
    /// where the names an `is` in it binds are visible.
    is_scope_end: Option<usize>,
    /// The variable the value a pattern is walked for comes out of, the root
    /// of the names it binds.
    pattern_root: Option<usize>,
    /// Roots of the names the compiler binds and nobody can write, like the
    /// value of a `for` loop before it's given the loop variable's name.
    hidden_roots: HashMap<String, Option<usize>>,
}

impl<'a> Walker<'a> {
    fn new(index: &'a mut Index, file: usize, checked: bool) -> Self {
        Self { index, file, scopes: vec![HashMap::new()], class: None, function: None, checked, is_scope_end: None,
            pattern_root: None, hidden_roots: HashMap::new() }
    }

    /// Walks `pattern` like [`Walker::pattern`], for a value that comes out of `value`.
    fn pattern_of(&mut self, value: &Expr, pattern: &Pattern, from: &Span, scope_end: usize) {
        let root = self.root_def(value);
        let outer = std::mem::replace(&mut self.pattern_root, root);
        self.pattern(pattern, from, scope_end);
        self.pattern_root = outer;
    }

    /// Declares the name `name` a pattern binds.
    fn bind(&mut self, name: &str, span: Span, ty: &Type, scope_end: usize) {
        let id = self.declare_local(name, span, DefKind::Variable, ty, false, scope_end);
        if self.index.defs[id].root.is_none() && self.pattern_root != Some(id) {
            self.index.defs[id].root = self.pattern_root;
        }
    }

    /// Walks `condition` of an `if` or `while` whose body ends at line `end`,
    /// in a scope of its own for the names an `is` in it binds. The caller
    /// walks the body and closes the scope.
    fn condition(&mut self, condition: &Expr, end: usize) {
        self.scopes.push(HashMap::new());
        let outer = self.is_scope_end.replace(end);
        self.expr(condition);
        self.is_scope_end = outer;
    }

    /// Ends the scope of the top-level variables.
    fn close_top_level(&mut self) {
        self.scopes.truncate(1);
    }

    fn lookup(&self, name: &str) -> Option<usize> {
        self.scopes.iter().rev().find_map(|scope| scope.get(name).copied())
    }

    /// Declares the parameter or variable `name` at `span`, visible until `scope_end`.
    fn declare_local(&mut self, name: &str, span: Span, kind: DefKind, ty: &Type, mutable: bool, scope_end: usize) -> usize {
        let file = self.file;
        let function = self.function;
        let id = self.index.def_at_or(file, &span, || {
            let mut def = Def::new(name, kind, Some(file), span.clone());
            def.mutable = mutable;
            def.function = function;
            def.scope_end = scope_end;
            def.unchecked = true;
            def
        });
        if self.checked {
            self.index.defs[id].unchecked = false;
        }
        // Templates leave types open, their checked instances fill them in
        if self.index.defs[id].ty == Type::Unknown {
            self.index.defs[id].ty = ty.clone();
        }
        self.scopes.last_mut().unwrap().insert(name.to_string(), id);
        id
    }

    fn reference(&mut self, span: Span, def: usize, kind: RefKind) {
        self.index.add_ref(self.file, span, def, kind);
    }

    /// Marks the variable at the root of `expr`, like `p` in `p.a.b`, as changed,
    /// and what it comes out of, like `decl` of `body` in `match decl.ty { Function(body) => ... }`.
    fn mutate_root(&mut self, expr: &Expr) {
        let mut next = self.root_def(expr);
        // Bounded, in case roots shared by a template and its instances loop
        for _ in 0..64 {
            let Some(def) = next else { break };
            self.index.defs[def].mutations += 1;
            next = self.index.defs[def].root;
        }
    }

    fn root_def(&self, expr: &Expr) -> Option<usize> {
        match &expr.kind {
            ExprKind::Identifier(name) => self.lookup(name)
                .or_else(|| self.hidden_roots.get(name).copied().flatten()),
            ExprKind::FieldAccess { object, .. } | ExprKind::Index { object, .. } => self.root_def(object),
            ExprKind::Ref(inner) | ExprKind::Deref(inner) => self.root_def(inner),
            ExprKind::FunctionCall { receiver: Some(receiver), .. } => self.root_def(receiver),
            _ => None,
        }
    }

    /// Records a use of the class or enum named in the type annotation `ty` at `span`.
    /// References the classes and enums of the type `ty` written at `span`,
    /// with what's inside it, like `Vector` and `Dot` of `Vector<Dot>`.
    fn type_ref(&mut self, ty: &Type, span: &Span) {
        self.type_ref_from(ty, span);
    }

    /// [`Walker::type_ref`] for `ty` written at or after `from`. Gives where to
    /// look for what's written after it.
    fn type_ref_from(&mut self, ty: &Type, from: &Span) -> Span {
        match ty {
            Type::Ref(inner) | Type::Unique(inner) | Type::Shared(inner) | Type::Buffer(inner)
                | Type::Array(inner, _) | Type::Slice(inner) => self.type_ref_from(inner, from),
            // Also the fields of a variant like `Function => { args: ..., body: ... }`
            Type::Tuple(items) => items.iter().fold(from.clone(), |at, item| self.type_ref_from(item, &at)),
            Type::Generic { name, args } => {
                let at = self.named_type_ref(&template_name(name), from);
                args.iter().fold(at, |at, arg| self.type_ref_from(arg, &at))
            }
            // An instance keeps its type arguments in its name, like `Vector<Dot>`
            Type::Class(name) | Type::Enum(name) | Type::Object(name) => self.written_type_ref(name, from),
            _ => from.clone(),
        }
    }

    /// [`Walker::type_ref_from`] for a type as its name says, like `Vector<&Dot>`.
    fn written_type_ref(&mut self, name: &str, from: &Span) -> Span {
        let name = name.trim().trim_start_matches("mut ").trim_start_matches('&').trim();
        if let Some(items) = name.strip_prefix('(').and_then(|n| n.strip_suffix(')')) {
            return split_type_args(items).into_iter().fold(from.clone(), |at, item| self.written_type_ref(item, &at));
        }
        let at = self.named_type_ref(&template_name(name), from);
        let args = name.find('<').and_then(|start| name.rfind('>').map(|end| &name[start + 1..end]));
        split_type_args(args.unwrap_or("")).into_iter().fold(at, |at, arg| self.written_type_ref(arg, &at))
    }

    /// References the class or enum `name` written at or after `from`. Gives
    /// the position after it, `from` if it isn't a class or enum or isn't found.
    fn named_type_ref(&mut self, name: &str, from: &Span) -> Span {
        let def = self.index.key(&format!("class:{}", name)).or_else(|| self.index.key(&format!("enum:{}", name)));
        let Some(def) = def else { return from.clone() };
        let file = &self.index.files[self.file];
        // Written like `Option`, for `option::Option`
        let span = match file.spelling_at(from, name) {
            Some(spelling) => Some(Span { len: spelling.chars().count(), ..from.clone() }),
            None => file.word_after(from, name),
        };
        let Some(span) = span else { return from.clone() };
        let after = Span { col: span.col + span.len, len: 0, ..span.clone() };
        self.reference(span, def, RefKind::Read);
        after
    }

    fn block(&mut self, stmts: &[Stmt], scope_end: usize) {
        self.scopes.push(HashMap::new());
        for stmt in stmts {
            self.stmt(stmt);
        }
        self.close_scope(scope_end);
    }

    /// Ends the innermost scope, its locals stay visible until `scope_end`.
    fn close_scope(&mut self, scope_end: usize) {
        if let Some(scope) = self.scopes.pop() {
            for id in scope.into_values() {
                let def = &mut self.index.defs[id];
                def.scope_end = def.scope_end.min(scope_end);
            }
        }
    }

    /// Where the name of the function `def` is in a call like `Type::function(...)`
    /// starting at `call`: right after the first `::`.
    fn static_call_name(&self, call: &Span, def: usize) -> Option<Span> {
        let text = self.index.files[self.file].line(call.line);
        let rest: String = text.get(call.col..)?.iter().collect();
        let after = rest.find("::")? + 2;
        let col = call.col + rest[..after].chars().count();
        let name: Vec<char> = self.index.defs[def].name.chars().collect();
        is_word_at(text, col, &name).then(|| Span { line: call.line, col, len: name.len() })
    }

    /// The type of `value` in a generic template, which sema doesn't check, as
    /// far as it's written: a variable's, and that of a `for` loop's value
    fn unchecked_type(&self, value: &Expr) -> Type {
        let ExprKind::Identifier(name) = &value.kind else { return Type::Unknown };
        let declared = |name: &str| self.lookup(name).map(|d| self.index.defs[d].ty.clone()).unwrap_or(Type::Unknown);
        match name.strip_suffix("$value") {
            // The parser's `for` binds the value to `for$1$value`, its iterator is `for$1`
            Some(iterator) => self.index.item_type(&declared(iterator)),
            None => declared(name),
        }
    }

    /// Line of the `}` ending the block that starts at or after `from`.
    fn block_end(&self, from: &Span) -> usize {
        self.index.files[self.file].closing_brace(from).map(|(l, _)| l).unwrap_or(from.line)
    }

    fn decl(&mut self, decl: &Declaration) {
        match &decl.kind {
            DeclarationKind::Function { type_params, .. } if !type_params.is_empty() && self.checked => {
                // Sema only checks the instances of a generic template
                self.checked = false;
                self.decl(decl);
                self.checked = true;
            }
            DeclarationKind::Class { type_params, .. } | DeclarationKind::Enum { type_params, .. }
                if !type_params.is_empty() && self.checked => {
                self.checked = false;
                self.decl(decl);
                self.checked = true;
            }
            DeclarationKind::Function { name, params, body, return_type, .. } => {
                let file = self.file;
                // Instances are named like `max<int32>`, the code says `max`
                let name = template_name(name);
                let span = if self.class.as_deref() == Some(name.as_str()) && self.index.files[file].has_word(&decl.span, "Constructor") {
                    decl.span.clone()
                } else {
                    self.index.name_after(file, &decl.span, &name)
                };
                let function = self.index.def_at.get(&(file, span.line, span.col)).copied();
                let end = self.block_end(&span);

                let outer_function = std::mem::replace(&mut self.function, function);
                self.scopes.push(HashMap::new());
                self.params(params, end);
                if let Some(ret) = return_type {
                    // Return types have no position, they're found after the parameters
                    if let Some(name) = ret.class_name() {
                        if let Some(span) = self.index.files[file].word_after(&span, &template_name(&name)) {
                            self.type_ref(ret, &span);
                        }
                    }
                }
                if let Some(body) = body {
                    self.block(body, end);
                }
                self.close_scope(end);
                self.function = outer_function;
            }
            DeclarationKind::Class { name, fields, methods, .. } => {
                let outer = self.class.replace(template_name(name));

                // Field defaults can use the constructor's parameters
                let constructor = methods.iter().find_map(|m| match &m.kind {
                    DeclarationKind::Function { name: n, params, .. } if template_name(n) == template_name(name) =>
                        Some((m.span.clone(), params.clone())),
                    _ => None,
                });
                self.scopes.push(HashMap::new());
                if let Some((span, params)) = &constructor {
                    let file = self.file;
                    let function = self.index.def_at.get(&(file, span.line, span.col)).copied();
                    let outer_function = std::mem::replace(&mut self.function, function);
                    let end = self.block_end(span).max(span.line);
                    self.params(params, end);
                    self.function = outer_function;
                    // The constructor made from the fields declares its parameters where the fields are
                    for param in params {
                        if let Some(id) = self.lookup(&param.name).filter(|&id| self.index.defs[id].kind == DefKind::Field) {
                            self.index.defs[id].ctor_param = true;
                            self.index.defs[id].scope_end = end;
                        }
                    }
                }
                for field in fields {
                    self.type_ref(&field.ty, &field.ty_span);
                    if let Some(value) = &field.value {
                        self.expr(value);
                    }
                }
                self.scopes.pop();

                for method in methods {
                    self.decl(method);
                }
                self.class = outer;
            }
            DeclarationKind::Enum { name, fields, methods, .. } => {
                for (_, _, ty, span) in fields {
                    if *ty != Type::Void {
                        self.type_ref(ty, span);
                    }
                }
                let outer = self.class.replace(template_name(name));
                for method in methods {
                    self.decl(method);
                }
                self.class = outer;
            }
            DeclarationKind::Trait { methods, .. } => {
                for method in methods {
                    self.decl(method);
                }
            }
            DeclarationKind::Impl { trait_name, target, methods, .. } => {
                let file = self.file;
                if let Some(trait_def) = self.index.key(&format!("trait:{}", trait_name)) {
                    if let Some(span) = self.index.files[file].word_after(&decl.span, trait_name) {
                        self.reference(span, trait_def, RefKind::Read);
                    }
                }
                if let Some(owner) = target.owner_name() {
                    if let Some(span) = self.index.files[file].word_after(&decl.span, &template_name(&owner)) {
                        self.type_ref(target, &span);
                    }
                }

                let outer = self.class.replace(template_name(&target.owner_name().unwrap_or_default()));
                for method in methods {
                    // Default methods copied from the trait are walked with the trait
                    let DeclarationKind::Function { name, .. } = &method.kind else { continue };
                    if self.index.written_in(file, &decl.span, method, name) {
                        self.decl(method);
                    }
                }
                self.class = outer;
            }
            DeclarationKind::Extern(ExternItem::Type { name, methods, .. }) => {
                let outer = self.class.replace(name.clone());
                for method in methods {
                    self.decl(method);
                }
                self.class = outer;
            }
            DeclarationKind::Extern(ExternItem::Link(_)) => {}
        }
    }

    fn params(&mut self, params: &[Param], scope_end: usize) {
        let file = self.file;
        for param in params {
            let span = if param.name == "self" {
                param.ty_span.clone()
            } else {
                self.index.files[file].word_before(&param.ty_span, &param.name).unwrap_or(param.ty_span.clone())
            };
            if param.name != "self" {
                self.type_ref(&param.ty, &param.ty_span);
            }
            if let Some(value) = &param.value {
                self.expr(value);
            }
            self.declare_local(&param.name, span, DefKind::Param, &param.ty, param.mutable, scope_end);
        }
    }

    fn stmt(&mut self, stmt: &Stmt) {
        let file = self.file;
        match &stmt.kind {
            StmtKind::Declaration(decl) => self.decl(decl),
            StmtKind::Expression(expr) | StmtKind::Return(expr) => self.expr(expr),
            StmtKind::Import(_) => {}
            StmtKind::Instantiation { name, typedef, value, mutable } => {
                self.expr(value);
                let after_keyword = Span { col: stmt.span.col + 1, ..stmt.span.clone() };
                let span = self.index.files[file].word_after(&after_keyword, name).unwrap_or(stmt.span.clone());
                if let Some(ty) = typedef {
                    if let Some(type_name) = ty.class_name().or_else(|| match ty { Type::Generic { name, .. } => Some(name.clone()), _ => None }) {
                        if let Some(type_span) = self.index.files[file].word_after(&span, &template_name(&type_name)) {
                            if type_span.line == span.line {
                                self.type_ref(ty, &type_span);
                            }
                        }
                    }
                }
                let ty = match &value.ty {
                    Type::Unknown => typedef.clone().unwrap_or_else(|| self.unchecked_type(value)),
                    ty => ty.clone(),
                };
                let id = self.declare_local(name, span, DefKind::Variable, &ty, *mutable, usize::MAX);
                // `mut s = self.span` with a struct copies it, changing `s` leaves `self.span` as it is
                if *mutable && self.index.is_struct(&ty) {
                    self.index.defs[id].copy_of = place_text(value);
                }
                // A `for` loop's hidden iterator `for$1 = values` and its variable `x = for$1$value`
                // stand for the values, changing them changes those
                let made_up = |name: &str| name.contains('$');
                let from_loop = made_up(name) || matches!(&value.kind, ExprKind::Identifier(v) if made_up(v));
                if from_loop && self.index.defs[id].root.is_none() {
                    let root = self.root_def(value).filter(|&root| root != id);
                    self.index.defs[id].root = root;
                }
            }
            StmtKind::Destructure { names, value, mutable } => {
                self.expr(value);
                let types = match &value.ty {
                    Type::Tuple(types) => types.clone(),
                    _ => vec![],
                };
                let mut after = stmt.span.clone();
                for (i, name) in names.iter().enumerate() {
                    if let Some(span) = self.index.files[file].word_after(&after, name) {
                        after = Span { col: span.col + span.len, ..span.clone() };
                        if name != "_" {
                            let ty = types.get(i).cloned().unwrap_or(Type::Unknown);
                            self.declare_local(name, span, DefKind::Variable, &ty, *mutable, usize::MAX);
                        }
                    }
                }
            }
            // The names are variables until the block ends, like the one of `let`
            StmtKind::Bind { value, pattern, otherwise } => {
                self.expr(value);
                if let Some(otherwise) = otherwise {
                    for stmt in &otherwise.stmts {
                        self.stmt(stmt);
                    }
                }
                self.pattern_of(value, pattern, &stmt.span, usize::MAX);
            }
            StmtKind::While { condition, body } => {
                let end = self.block_end(&stmt.span);
                self.condition(condition, end);
                self.block(body, end);
                self.close_scope(end);
            }
            StmtKind::Break | StmtKind::Continue => {}
        }
    }

    /// Walks an `if` starting at `span`. Each branch is its own scope.
    fn if_branches(&mut self, span: &Span, condition: &Expr, then_block: &Block, else_block: Option<&Block>) {
        let file = self.file;
        let then_end = self.index.files[file].closing_brace(span);
        let then_end_line = then_end.map(|(l, _)| l).unwrap_or(span.line);
        self.condition(condition, then_end_line);
        self.value_block(then_block, then_end_line);
        self.close_scope(then_end_line);
        if let Some(else_block) = else_block {
            let else_start = then_end.map(|(line, col)| Span { line, col: col + 1, len: 0 }).unwrap_or(span.clone());
            let else_end = self.block_end(&else_start);
            self.value_block(else_block, else_end);
        }
    }

    /// Walks `block`, a scope whose variables are visible until `scope_end`.
    fn value_block(&mut self, block: &Block, scope_end: usize) {
        self.scopes.push(HashMap::new());
        for stmt in &block.stmts {
            self.stmt(stmt);
        }
        if let Some(value) = &block.value {
            self.expr(value);
        }
        self.close_scope(scope_end);
    }

    /// Walks the match pattern `pattern` written at or after `from`. The names
    /// it binds are visible until `scope_end`.
    fn pattern(&mut self, pattern: &Pattern, from: &Span, scope_end: usize) {
        let file = self.file;
        match pattern {
            Pattern::EnumVariant { enum_name, variant, payload } => {
                let enum_key = template_name(enum_name);
                // The pattern names the template, like `Option` for `Option<int32>`
                let enum_span = self.index.files[file].word_after(from, &enum_key);
                if let (Some(enum_def), Some(span)) = (self.index.key(&format!("enum:{}", enum_key)), enum_span.clone()) {
                    self.reference(span, enum_def, RefKind::Read);
                }
                let after_enum = enum_span.map(|s| Span { col: s.col + s.len, ..s }).unwrap_or(from.clone());
                let variant_def = self.index.key(&format!("variant:{}::{}", enum_key, variant));
                let variant_span = self.index.files[file].word_after(&after_enum, variant);
                if let (Some(def), Some(span)) = (variant_def, variant_span.clone()) {
                    self.reference(span, def, RefKind::Read);
                }
                let after_variant = variant_span.map(|s| Span { col: s.col + s.len, ..s }).unwrap_or(after_enum);
                match payload.as_deref() {
                    // A name in an unchecked template has no type from sema, the
                    // variant's like `T` is all there is
                    Some(Pattern::Literal(Expr { kind: ExprKind::Identifier(name), span, ty: Type::Unknown })) if is_written_name(name) => {
                        let ty = variant_def.map(|d| self.index.defs[d].ty.clone()).unwrap_or(Type::Unknown);
                        self.bind(name, span.clone(), &ty, scope_end);
                    }
                    // Sema's types of this instance, like `Token` of `Ok(token)` on a `Result<Token, String>`
                    Some(payload) => self.pattern(payload, &after_variant, scope_end),
                    None => {}
                }
            }
            // A name matches anything and binds it. The compiler's own, like the value
            // of a `for` loop, aren't written anywhere
            Pattern::Literal(Expr { kind: ExprKind::Identifier(name), span, ty }) => {
                if is_written_name(name) {
                    self.bind(name, span.clone(), ty, scope_end);
                } else {
                    self.hidden_roots.insert(name.clone(), self.pattern_root);
                }
            }
            Pattern::Literal(expr) => self.expr(expr),
            Pattern::Wildcard => {}
            Pattern::List { before, rest, after } => {
                for item in before {
                    self.pattern(item, from, scope_end);
                }
                if let Some(rest) = rest {
                    if let Some(name) = &rest.binding {
                        if let Some(span) = self.index.files[file].word_after(&rest.span, name) {
                            self.bind(name, span, &rest.ty, scope_end);
                        }
                    }
                }
                let after_rest = rest.as_ref().map(|r| r.span.clone()).unwrap_or(from.clone());
                for item in after {
                    self.pattern(item, &after_rest, scope_end);
                }
            }
            Pattern::Tuple(items) => {
                for item in items {
                    self.pattern(item, from, scope_end);
                }
            }
            // Only left in templates, sema turns it into a tuple pattern
            Pattern::Fields { fields, .. } => {
                for (_, item, _) in fields {
                    self.pattern(item, from, scope_end);
                }
            }
            Pattern::Or(alternatives) => {
                for alternative in alternatives {
                    self.pattern(alternative, from, scope_end);
                }
            }
            // Only left in templates, sema leaves the plain name
            Pattern::Mut(inner) => self.pattern(inner, from, scope_end),
        }
    }

    /// Walks a match on `scrutinee`. A binding in an arm's pattern is visible
    /// in that arm only.
    fn match_arms(&mut self, scrutinee: &Expr, arms: &[MatchArm]) {
        let file = self.file;
        self.expr(scrutinee);
        for arm in arms {
            self.scopes.push(HashMap::new());
            let arm_end = arm.block.stmts.iter().map(|s| s.span.line)
                .chain(arm.block.value.iter().map(|v| v.span.line))
                .max()
                .unwrap_or(arm.span.line);
            let arm_end = if self.index.files[file].line(arm.span.line).contains(&'{') { self.block_end(&arm.span).max(arm_end) } else { arm_end };
            self.pattern_of(scrutinee, &arm.pattern, &arm.span, arm_end);
            if let Some(guard) = &arm.guard {
                self.expr(guard);
            }
            for stmt in &arm.block.stmts {
                self.stmt(stmt);
            }
            if let Some(value) = &arm.block.value {
                self.expr(value);
            }
            self.close_scope(arm_end);
        }
    }

    fn expr(&mut self, expr: &Expr) {
        let file = self.file;
        match &expr.kind {
            ExprKind::Match { scrutinee, arms } => self.match_arms(scrutinee, arms),
            // The names are visible in the body of the `if` or `while` it's the condition of
            // Only in templates sema doesn't check, it makes it a match arm otherwise
            ExprKind::Leave(stmt) => self.stmt(stmt),
            ExprKind::Is { value, pattern } => {
                self.expr(value);
                let end = self.is_scope_end.unwrap_or(expr.span.line);
                self.pattern_of(value, pattern, &expr.span, end);
            }
            ExprKind::If { condition, then_block, else_block } =>
                self.if_branches(&expr.span, condition, then_block, else_block.as_ref()),
            ExprKind::Ternary { condition, then_value, else_value } => {
                self.expr(condition);
                self.expr(then_value);
                self.expr(else_value);
            }
            ExprKind::Identifier(name) => {
                if let Some(def) = self.lookup(name) {
                    self.reference(expr.span.clone(), def, RefKind::Read);
                } else if let Some(def) = self.global(name) {
                    self.reference(expr.span.clone(), def, RefKind::Read);
                }
            }
            // `Shape::Rect(2, 3)`, which sema makes a call of the variant's constructor `Shape__Rect`
            ExprKind::FunctionCall { name, params, receiver: None, mangled: Some(mangled), .. }
                if mangled.strip_prefix(name.as_str()).and_then(|rest| rest.strip_prefix("__"))
                    .is_some_and(|tag| self.index.key(&format!("variant:{}::{}", template_name(name), tag)).is_some()) =>
            {
                let tag = &mangled[name.len() + 2..];
                self.variant_ref(expr, name, tag);
                for param in params {
                    self.expr(param);
                }
            }
            ExprKind::FunctionCall { name, params, receiver, mangled, .. } => {
                if let Some(receiver) = receiver {
                    self.expr(receiver);
                }
                let callee = self.callee(name, receiver.as_deref(), mangled.as_deref());
                if let Some(def) = callee {
                    if let Some(spelling) = self.index.files[file].spelling_at(&expr.span, name) {
                        let span = Span { len: spelling.chars().count(), ..expr.span.clone() };
                        self.reference(span, def, RefKind::Read);
                    } else if let Some(span) = self.static_call_name(&expr.span, def) {
                        // `Type::function(...)`, whose function is named after the `::`
                        self.reference(span, def, RefKind::Read);
                    } else if let Some(spelling) = self.index.files[file].spelling_at(&expr.span, &self.index.defs[def].name.clone()) {
                        // A call by another name than the function's mangled one, like
                        // `text.try_as<int32>()` calling the impl of `TryAs<String>` for `int32`
                        let span = Span { len: spelling.chars().count(), ..expr.span.clone() };
                        self.reference(span, def, RefKind::Read);
                    }
                    if self.index.defs[def].mut_self {
                        match receiver {
                            // A `for` loop's own `for$1.next()` only moves its hidden iterator on
                            Some(receiver) if matches!(&receiver.kind, ExprKind::Identifier(v) if v.contains('$')) => {}
                            Some(receiver) => self.mutate_root(receiver),
                            // `self.change()` written as `change()` inside a method
                            None => if let Some(self_def) = self.lookup("self") {
                                self.index.defs[self_def].mutations += 1;
                            },
                        }
                    }
                }
                // A C function can write through what it's lent, like an out-parameter
                // `&target` or a `&Buffer` it reads into
                let writes_through = callee.is_some_and(|def| self.index.defs[def].kind == DefKind::Function && !self.index.defs[def].has_body);
                let mut_ref_params = callee.map(|def| self.index.defs[def].mut_ref_params.clone()).unwrap_or_default();
                for (i, param) in params.iter().enumerate() {
                    self.expr(param);
                    // A `mut &` parameter may change what it's given, like `set(&p)`, or
                    // `set(p)` passing on a `mut p: &Point`
                    if mut_ref_params.get(i).copied().unwrap_or(false) {
                        match &param.kind {
                            ExprKind::Ref(place) => self.mutate_root(place),
                            _ => self.mutate_root(param),
                        }
                    } else if writes_through {
                        match &param.kind {
                            ExprKind::Ref(place) => self.mutate_root(place),
                            ExprKind::Identifier(_) if matches!(param.ty, Type::Ref(_)) => self.mutate_root(param),
                            _ => {}
                        }
                    }
                }
            }
            ExprKind::FieldAccess { object, field } => {
                self.expr(object);
                if let Some(def) = self.field_def(object, field) {
                    self.reference(expr.span.clone(), def, RefKind::Read);
                }
            }
            ExprKind::Assignment { lhs, rhs } => {
                self.expr(rhs);
                match &lhs.kind {
                    ExprKind::Identifier(name) => {
                        if let Some(def) = self.lookup(name) {
                            self.reference(lhs.span.clone(), def, RefKind::Write);
                        }
                    }
                    ExprKind::FieldAccess { object, field } => {
                        self.expr(object);
                        if let Some(def) = self.field_def(object, field) {
                            self.reference(lhs.span.clone(), def, RefKind::Write);
                        }
                        self.mutate_root(object);
                        // The `s` of `s.a.b = 1` was counted as read, but only says where to write
                        let mut base = &**object;
                        while let ExprKind::FieldAccess { object, .. } = &base.kind {
                            base = object;
                        }
                        if let ExprKind::Identifier(name) = &base.kind {
                            if let Some(def) = self.lookup(name) {
                                self.index.defs[def].field_writes += 1;
                            }
                        }
                    }
                    // `a[i] = v` changes the array `a`
                    ExprKind::Index { object, .. } => {
                        self.expr(lhs);
                        self.mutate_root(object);
                    }
                    // `p = value` through a `mut p: &T` writes the value `p` refers to
                    ExprKind::Deref(inner) => match &inner.kind {
                        ExprKind::Identifier(name) => if let Some(def) = self.lookup(name) {
                            self.reference(lhs.span.clone(), def, RefKind::Write);
                        }
                        _ => self.expr(lhs),
                    }
                    _ => self.expr(lhs),
                }
            }
            ExprKind::BinaryExpr { lhs, rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            ExprKind::SliceOf(value) => self.expr(value),
            ExprKind::SliceLiteral(values) => {
                for value in values {
                    self.expr(value);
                }
            }
            ExprKind::Convert { value, target } => {
                self.expr(value);
                if let Some(name) = target.class_name() {
                    if let Some(span) = self.index.files[file].word_after(&value.span, &name) {
                        self.type_ref(target, &span);
                    }
                }
            }
            ExprKind::Negation(inner) | ExprKind::Not(inner) => self.expr(inner),
            ExprKind::ArrayLiteral(values) | ExprKind::Tuple(values) => {
                for value in values {
                    self.expr(value);
                }
            }
            ExprKind::Index { object, index } => {
                self.expr(object);
                self.expr(index);
            }
            ExprKind::CharLiteral(_) => {}
            ExprKind::Ref(inner) => {
                self.expr(inner);
                if let Some(def) = self.root_def(inner) {
                    self.index.defs[def].borrowed = true;
                }
            }
            ExprKind::Print(inner) => {
                self.builtin(&expr.span, "print", "builtin:print");
                self.expr(inner);
            }
            ExprKind::Unique(inner) => {
                self.builtin(&expr.span, "unique", "builtin:unique");
                self.expr(inner);
            }
            ExprKind::Shared(inner) => {
                self.builtin(&expr.span, "shared", "builtin:shared");
                self.expr(inner);
            }
            ExprKind::Deref(inner) | ExprKind::Kept(inner) => self.expr(inner),
            ExprKind::NewBuffer(capacity) => {
                self.builtin(&expr.span, "Buffer", "builtin:Buffer");
                self.expr(capacity);
            }
            ExprKind::ColonAccess { name, tag, .. } => self.variant_ref(expr, name, tag),
            ExprKind::EnumInit { name, tag, value, .. } => {
                self.variant_ref(expr, name, tag);
                self.expr(value);
            }
            ExprKind::StructInit { class, fields, .. } => {
                let class_name = template_name(class);
                if let Some(def) = self.index.key(&format!("class:{}", class_name)) {
                    if self.index.files[file].has_word(&expr.span, &class_name) {
                        self.reference(Span { len: class_name.chars().count(), ..expr.span.clone() }, def, RefKind::Read);
                    }
                }
                for (field, value) in fields {
                    if let Some(def) = self.index.key(&format!("field:{}.{}", class_name, field)) {
                        if let Some(span) = self.index.files[file].word_before(&value.span, field) {
                            self.reference(span, def, RefKind::Read);
                        }
                    }
                    self.expr(value);
                }
            }
            ExprKind::Lambda { params, body, .. } => {
                self.scopes.push(HashMap::new());
                let end = body.stmts.iter().map(|s| s.span.line)
                    .chain(body.value.iter().map(|v| v.span.line))
                    .max()
                    .unwrap_or(expr.span.line);
                for param in params {
                    // A function used as a value has made up parameters, they aren't in the code
                    if param.name.contains('$') {
                        continue;
                    }
                    let ty = param.ty.clone().unwrap_or(Type::Unknown);
                    self.declare_local(&param.name, param.span.clone(), DefKind::Param, &ty, false, end);
                }
                for stmt in &body.stmts {
                    self.stmt(stmt);
                }
                if let Some(value) = &body.value {
                    self.expr(value);
                }
                self.close_scope(end);
            }
            ExprKind::ModuleImport { .. } | ExprKind::Boolean(_) | ExprKind::FloatLiteral(_)
            | ExprKind::IntLiteral(_) | ExprKind::StringLiteral(_) => {}
        }
    }

    /// A function, class or enum named `name` at the top level.
    fn global(&self, name: &str) -> Option<usize> {
        ["fn", "class", "enum", "trait"].iter().find_map(|kind| self.index.key(&format!("{}:{}", kind, name)))
    }

    /// The definition of the function or method a call of `name` calls.
    fn callee(&self, name: &str, receiver: Option<&Expr>, mangled: Option<&str>) -> Option<usize> {
        if let Some(mangled) = mangled {
            // A slice's built-in `len`
            if mangled == crate::sema::SLICE_LEN {
                return self.index.key("fn:Slice.len");
            }
            if let Some(def) = self.index.key(&format!("fn:{}", template_name(mangled))) {
                return Some(def);
            }
        }
        if let Some(owner) = receiver.and_then(|r| self.type_name_of(r)).map(|o| template_name(&o)) {
            if let Some(def) = self.index.key(&format!("fn:{}_{}", owner, name)) {
                return Some(def);
            }
            let from_impl = self.index.impl_methods.get(&owner)
                .and_then(|methods| methods.iter().copied().find(|&m| self.index.defs[m].name == name));
            if from_impl.is_some() {
                return from_impl;
            }
        }
        if receiver.is_none() {
            return self.index.key(&format!("fn:{}", name)).or_else(|| self.index.key(&format!("class:{}", name)));
        }
        None
    }

    /// The definition of the field `field` of `object`.
    fn field_def(&self, object: &Expr, field: &str) -> Option<usize> {
        let class = self.type_name_of(object)?;
        self.index.key(&format!("field:{}.{}", template_name(&class), field))
    }

    /// Name of the type of `expr`, like `Point`. `self` in an unchecked
    /// template has no type yet, but it's the walked class.
    fn type_name_of(&self, expr: &Expr) -> Option<String> {
        if matches!(&expr.kind, ExprKind::Identifier(name) if name == "self") && expr.ty == Type::Unknown {
            return self.class.clone();
        }
        let ty = match &expr.ty {
            Type::Unknown => {
                // A field of `self` in a template, like `self.data`, has the field's declared type
                let ExprKind::FieldAccess { object, field } = &expr.kind else { return None };
                let def = self.field_def(object, field)?;
                self.index.defs[def].ty.clone()
            }
            ty => ty.clone(),
        };
        ty.class_name().or_else(|| ty.owner_name()).or_else(|| match ty {
            Type::Generic { name, .. } => Some(name),
            Type::Buffer(_) => Some("Buffer".to_string()),
            _ => None,
        })
    }

    fn builtin(&mut self, span: &Span, word: &str, key: &str) {
        if let Some(def) = self.index.key(key) {
            if self.index.files[self.file].has_word(span, word) {
                self.reference(Span { len: word.len(), ..span.clone() }, def, RefKind::Read);
            }
        }
    }

    /// Records the uses of the enum `name` and its variant `tag` in `expr`, like `Color::Red`.
    fn variant_ref(&mut self, expr: &Expr, name: &str, tag: &str) {
        let file = self.file;
        let enum_name = template_name(name);
        if let Some(def) = self.index.key(&format!("enum:{}", enum_name)) {
            // Written like `Option`, for `option::Option`
            if let Some(spelling) = self.index.files[file].spelling_at(&expr.span, &enum_name) {
                self.reference(Span { len: spelling.chars().count(), ..expr.span.clone() }, def, RefKind::Read);
            }
        }
        if let Some(def) = self.index.key(&format!("variant:{}::{}", enum_name, tag)) {
            if let Some(span) = self.index.files[file].word_after(&Span { col: expr.span.col + 1, ..expr.span.clone() }, tag) {
                self.reference(span, def, RefKind::Read);
            }
        }
    }
}
