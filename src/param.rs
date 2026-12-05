use crate::{expression::Expr, span::Span, r#type::Type};

#[derive(Debug, Clone)]
pub struct Param {
    pub name: String,
    pub ty: Type,
    pub ty_span: Span,
    pub value: Option<Box<Expr>>,
    pub mutable: bool,
    /// `expr: &Expression is FunctionCall`: the variant the argument has to be.
    pub refine: Option<Refine>,
}

/// The variant a parameter's argument has to be, like `FunctionCall` in
/// `expr: &Expression is FunctionCall`. Callers have to know it is, from a
/// `match`, an `is` or a `bind` on it, and inside the function a `bind` of
/// that variant needs no `??`.
///
/// For a class the variant belongs to one of its enum fields. Sema finds the
/// field if only one fits, otherwise it's written, like `Expression.kind is FunctionCall`.
/// For an enum parameter the variant is the parameter's own.
#[derive(Debug, Clone)]
pub struct Refine {
    /// The field written after the type, like `kind` in `Expression.kind is FunctionCall`.
    pub field: Option<String>,
    /// The enum written before the variant, like `ExprKind` in `is ExprKind::FunctionCall`.
    pub enum_name: Option<String>,
    pub variant: String,
    pub span: Span,
    /// Whether sema put the check at the start of the function's body already.
    pub inserted: bool,
}

impl Param {
    /// Creates a parameter of a built-in function, which has no position in any source file.
    pub fn builtin(name: &str, ty: Type) -> Self {
        Self { name: name.to_string(), ty, ty_span: Span { line: 0, col: 0, len: 0 }, value: None, mutable: false, refine: None }
    }
}
