use crate::{expression::{Block, Expr, ExprKind}, span::Span, statement::{Stmt, StmtKind}, r#type::Type};

#[derive(Debug, Clone)]
pub struct Param {
    pub name: String,
    pub ty: Type,
    pub ty_span: Span,
    pub value: Option<Box<Expr>>,
    pub mutable: bool,
    /// `expr: &Expression is FunctionCall`: the variant the argument has to be.
    pub refine: Option<Refine>,
    /// Whether the function only calls this parameter, a function value, and
    /// never keeps it, see [`only_calls`]. A lambda written right in a call for
    /// it can't outlive the call, so it uses the variables around it in place
    /// and may change them.
    pub only_called: bool,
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
        Self { name: name.to_string(), ty, ty_span: Span { line: 0, col: 0, len: 0 }, value: None, mutable: false, refine: None, only_called: false }
    }
}

/// Whether the function body `body` only calls its parameter `name`, like
/// `f(x)`, and never uses it as a value: it doesn't store, return or pass on
/// `f`, and no lambda in it uses `f`, it could keep it. Anything unsure, like
/// a variable hiding the parameter, counts as keeping it.
pub fn only_calls(body: &[Stmt], name: &str) -> bool {
    stmts_only_call(body, name, true)
}

/// [`only_calls`] for statements. Calls of `name` are fine if `calls` is
/// true, inside a lambda they aren't.
fn stmts_only_call(stmts: &[Stmt], name: &str, calls: bool) -> bool {
    stmts.iter().all(|stmt| match &stmt.kind {
        // A function declared inside can't see the parameter
        StmtKind::Declaration(_) | StmtKind::Import(_) | StmtKind::Break | StmtKind::Continue => true,
        StmtKind::Expression(value) | StmtKind::Return(value)
        | StmtKind::Instantiation { value, .. } | StmtKind::Destructure { value, .. } => expr_only_calls(value, name, calls),
        StmtKind::Bind { value, otherwise, .. } => expr_only_calls(value, name, calls)
            && otherwise.as_ref().is_none_or(|block| block_only_calls(block, name, calls)),
        StmtKind::While { condition, body } => expr_only_calls(condition, name, calls) && stmts_only_call(body, name, calls),
    })
}

fn block_only_calls(block: &Block, name: &str, calls: bool) -> bool {
    stmts_only_call(&block.stmts, name, calls) && block.value.as_deref().is_none_or(|value| expr_only_calls(value, name, calls))
}

fn expr_only_calls(expr: &Expr, name: &str, calls: bool) -> bool {
    let all = |values: &[Expr]| values.iter().all(|value| expr_only_calls(value, name, calls));
    match &expr.kind {
        ExprKind::Identifier(used) => used != name,
        ExprKind::FunctionCall { name: called, params, receiver, .. } => {
            // `x.f()` is a method, not the parameter
            let calls_it = receiver.is_none() && called == name;
            (calls || !calls_it) && all(params) && receiver.as_deref().is_none_or(|r| expr_only_calls(r, name, calls))
        }
        ExprKind::Lambda { body, .. } => block_only_calls(body, name, false),

        ExprKind::Boolean(_) | ExprKind::CharLiteral(_) | ExprKind::FloatLiteral(_) | ExprKind::IntLiteral(_)
        | ExprKind::StringLiteral(_) | ExprKind::ColonAccess { .. } | ExprKind::ModuleImport { .. } => true,

        ExprKind::Convert { value: inner, .. } | ExprKind::SliceOf(inner) | ExprKind::Negation(inner) | ExprKind::Not(inner)
        | ExprKind::Unique(inner) | ExprKind::Shared(inner) | ExprKind::Deref(inner) | ExprKind::Kept(inner)
        | ExprKind::NewBuffer(inner) | ExprKind::Print(inner) | ExprKind::Ref(inner) | ExprKind::EnumInit { value: inner, .. }
        | ExprKind::FieldAccess { object: inner, .. } | ExprKind::Is { value: inner, .. } => expr_only_calls(inner, name, calls),

        ExprKind::Tuple(values) | ExprKind::SliceLiteral(values) | ExprKind::ArrayLiteral(values) => all(values),
        ExprKind::StructInit { fields, .. } => fields.iter().all(|(_, value)| expr_only_calls(value, name, calls)),
        ExprKind::Index { object: a, index: b } | ExprKind::Assignment { lhs: a, rhs: b } | ExprKind::BinaryExpr { lhs: a, rhs: b, .. } =>
            expr_only_calls(a, name, calls) && expr_only_calls(b, name, calls),
        ExprKind::Ternary { condition, then_value, else_value } =>
            expr_only_calls(condition, name, calls) && expr_only_calls(then_value, name, calls) && expr_only_calls(else_value, name, calls),
        ExprKind::If { condition, then_block, else_block } => expr_only_calls(condition, name, calls)
            && block_only_calls(then_block, name, calls)
            && else_block.as_ref().is_none_or(|block| block_only_calls(block, name, calls)),
        ExprKind::Match { scrutinee, arms } => expr_only_calls(scrutinee, name, calls)
            && arms.iter().all(|arm| arm.guard.as_ref().is_none_or(|guard| expr_only_calls(guard, name, calls))
                && block_only_calls(&arm.block, name, calls)),
        ExprKind::Leave(stmt) => stmts_only_call(std::slice::from_ref(stmt.as_ref()), name, calls),
    }
}
