//! Moves a variable at its last use instead of copying it.
//!
//! Sema copies a variable whose type is copied, like a `String` or a struct
//! holding one, wherever it's used as a value: it wraps it in a [`COPY`]. After
//! a variable's last use nothing reads it, so there the copy is left out and the
//! value moves. That saves one more user counted on each `Shared` and one less
//! when the variable is dropped. Nothing else changes: the variable is gone
//! either way.
//!
//! First every variable gets a number of its own, following the scopes, so two
//! variables with the same name, like `location` in two loops, are told apart,
//! see [`Resolver`]. Then the last uses are found by walking the body backwards
//! with the variables used later on, `live`, see [`Backwards`]. A use of a
//! variable that isn't live is its last. Branches each start from what's live
//! after them, loops count everything used in them as live, since the next
//! round uses it again.
//!
//! Only variables that are safe to move are considered: nothing may look into
//! them through a reference, since without the copy the value could be freed
//! under it.

use std::collections::{HashMap, HashSet};

use crate::{expression::{Block, Expr, ExprKind, Pattern}, sema::COPY, span::Span, statement::{Stmt, StmtKind}, r#type::Type};

/// A variable of the function, numbered in the order it's declared.
type Var = usize;

/// Where a name is written, with the name: the same name at the same place is
/// the same variable, also where sema repeated an expression.
type Key = (usize, usize, String);

fn key(span: &Span, name: &str) -> Key {
    (span.line, span.col, name.to_string())
}

/// Leaves out the copies at the last uses of the variables of a function with
/// the parameters `params` and the checked body `body`. `holds_ref` tells if
/// a value of a type can point into another value, like an `Option<&T>`.
///
/// Returns where those last uses are, they don't copy anymore. Also the last
/// uses of variables assigned to: those still copy, but as nothing reads the
/// variable afterwards, the copy can't be told apart from a move.
pub fn move_last_uses(body: &mut [Stmt], params: &[(String, Type)], holds_ref: &dyn Fn(&Type) -> bool) -> Vec<Span> {
    let mut resolver = Resolver {
        scopes: vec![HashMap::new()],
        next: 0,
        uses: HashMap::new(),
        decls: HashMap::new(),
        candidates: HashSet::new(),
        excluded: HashSet::new(),
        assigned: HashSet::new(),
        roots: HashMap::new(),
        lambda_starts: Vec::new(),
        holds_ref,
    };
    for (name, ty) in params {
        let var = resolver.declare(name);
        if name != "self" && !matches!(ty, Type::Ref(_) | Type::Slice(_)) {
            resolver.candidates.insert(var);
        }
    }
    resolver.stmts(body);
    let unread: HashSet<Var> = resolver.candidates.difference(&resolver.excluded).copied().collect();
    if unread.is_empty() {
        return Vec::new();
    }
    let candidates = unread.difference(&resolver.assigned).copied().collect();

    let vars = Vars { uses: resolver.uses, decls: resolver.decls, roots: resolver.roots };
    let mut walk = Backwards { vars: &vars, candidates, unread, loops: Vec::new(), last_uses: Vec::new() };
    walk.stmts(body, &mut HashSet::new());
    walk.last_uses
}

/// Which variable each name in the body is.
struct Vars {
    /// The variable each use of a name is.
    uses: HashMap<Key, Var>,
    /// The variable each `let` or `mut` declares, by the statement's position.
    decls: HashMap<Key, Var>,
    /// The variable each binding of a `match`, `is` or `bind` looks into, like
    /// `token` for `name` in `match token.kind { Identifier(name) => ... }`.
    roots: HashMap<Var, Var>,
}

impl Vars {
    fn used(&self, expr: &Expr) -> Option<Var> {
        match &expr.kind {
            ExprKind::Identifier(name) => self.uses.get(&key(&expr.span, name)).copied(),
            _ => None,
        }
    }

    /// Adds `var` to `live`, and what it looks into: while a binding is used,
    /// the value it's in has to stay.
    fn mark_live(&self, mut var: Var, live: &mut HashSet<Var>) {
        live.insert(var);
        while let Some(&root) = self.roots.get(&var) {
            live.insert(root);
            var = root;
        }
    }

    /// Adds every variable `expr` uses, also in its blocks and lambdas, to `vars`.
    fn in_expr(&self, expr: &Expr, vars: &mut HashSet<Var>) {
        match &expr.kind {
            ExprKind::Identifier(_) => {
                if let Some(var) = self.used(expr) {
                    self.mark_live(var, vars);
                }
            }
            ExprKind::If { condition, then_block, else_block } => {
                self.in_expr(condition, vars);
                self.in_block(then_block, vars);
                if let Some(else_block) = else_block {
                    self.in_block(else_block, vars);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.in_expr(scrutinee, vars);
                for arm in arms {
                    self.in_block(&arm.block, vars);
                }
            }
            ExprKind::Leave(stmt) => self.in_stmts(std::slice::from_ref(stmt.as_ref()), vars),
            ExprKind::Lambda { body, .. } => self.in_block(body, vars),
            _ => for_each_child(expr, &mut |child| self.in_expr(child, vars)),
        }
    }

    fn in_block(&self, block: &Block, vars: &mut HashSet<Var>) {
        self.in_stmts(&block.stmts, vars);
        if let Some(value) = &block.value {
            self.in_expr(value, vars);
        }
    }

    fn in_stmts(&self, stmts: &[Stmt], vars: &mut HashSet<Var>) {
        for stmt in stmts {
            match &stmt.kind {
                StmtKind::Expression(expr) | StmtKind::Return(expr) | StmtKind::Import(expr)
                | StmtKind::Instantiation { value: expr, .. } | StmtKind::Destructure { value: expr, .. } => self.in_expr(expr, vars),
                StmtKind::Bind { value, otherwise, .. } => {
                    self.in_expr(value, vars);
                    if let Some(otherwise) = otherwise {
                        self.in_block(otherwise, vars);
                    }
                }
                StmtKind::While { condition, body } => {
                    self.in_expr(condition, vars);
                    self.in_stmts(body, vars);
                }
                StmtKind::Declaration(_) | StmtKind::Break | StmtKind::Continue => {}
            }
        }
    }
}

/// Walks the body from its start, giving each variable its number, see
/// [`Vars`], and finds the ones whose last use may move: declared by `let`,
/// `mut` or as a parameter, and never assigned, borrowed, used by a lambda or
/// given to anything that keeps a reference. What it's matched into is
/// fine: the bindings keep it live, see [`Vars::roots`].
struct Resolver<'a> {
    /// The variables in scope by name, innermost last.
    scopes: Vec<HashMap<String, Var>>,
    next: Var,
    uses: HashMap<Key, Var>,
    decls: HashMap<Key, Var>,
    candidates: HashSet<Var>,
    excluded: HashSet<Var>,
    /// Variables assigned to, and what they look into. They aren't moved, but
    /// their last uses still aren't copies anyone can tell apart.
    assigned: HashSet<Var>,
    roots: HashMap<Var, Var>,
    /// For each lambda being resolved, the first variable declared in it.
    lambda_starts: Vec<Var>,
    holds_ref: &'a dyn Fn(&Type) -> bool,
}

impl Resolver<'_> {
    fn declare(&mut self, name: &str) -> Var {
        let var = self.next;
        self.next += 1;
        self.scopes.last_mut().expect("there's always a scope").insert(name.to_string(), var);
        var
    }

    fn lookup(&self, name: &str) -> Option<Var> {
        self.scopes.iter().rev().find_map(|scope| scope.get(name).copied())
    }

    /// Declares the names `pattern` binds, which look into the value `matched`
    /// and never move themselves.
    fn bindings(&mut self, pattern: &Pattern, matched: &Expr) {
        let root = root(matched).and_then(|name| self.lookup(name));
        let mut names = Vec::new();
        pattern_names(pattern, &mut names);
        for name in names {
            let var = self.declare(&name);
            self.excluded.insert(var);
            if let Some(root) = root {
                self.roots.insert(var, root);
            }
        }
    }

    /// Excludes `var`, and what it looks into if it's a binding: a reference to
    /// the binding is one into that too.
    fn exclude(&mut self, mut var: Var) {
        self.excluded.insert(var);
        while let Some(&root) = self.roots.get(&var) {
            self.excluded.insert(root);
            var = root;
        }
    }

    /// Excludes the variable the place `expr` starts at, like `a` of `a.b[1]`.
    fn exclude_root(&mut self, expr: &Expr) {
        if let Some(var) = root(expr).and_then(|name| self.lookup(name)) {
            self.exclude(var);
        }
    }

    fn scoped(&mut self, f: impl FnOnce(&mut Self)) {
        self.scopes.push(HashMap::new());
        f(self);
        self.scopes.pop();
    }

    fn stmts(&mut self, stmts: &[Stmt]) {
        for stmt in stmts {
            self.stmt(stmt);
        }
    }

    fn block(&mut self, block: &Block) {
        self.scoped(|this| {
            this.stmts(&block.stmts);
            if let Some(value) = &block.value {
                this.expr(value);
            }
        });
    }

    fn stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Expression(expr) | StmtKind::Return(expr) | StmtKind::Import(expr) => self.expr(expr),
            // The value can't see the variable it gives, it may see one of the same name
            StmtKind::Instantiation { name, value, .. } => {
                self.expr(value);
                let var = self.declare(name);
                self.decls.insert(key(&stmt.span, name), var);
                if !name.contains('$') {
                    self.candidates.insert(var);
                }
            }
            StmtKind::Destructure { names, value, .. } => {
                self.expr(value);
                for name in names {
                    let var = self.declare(name);
                    self.decls.insert(key(&stmt.span, name), var);
                }
            }
            StmtKind::Bind { value, pattern, otherwise } => {
                self.expr(value);
                if let Some(otherwise) = otherwise {
                    self.block(otherwise);
                }
                self.bindings(pattern, value);
            }
            StmtKind::While { condition, body } => {
                self.expr(condition);
                self.scoped(|this| this.stmts(body));
            }
            StmtKind::Declaration(_) | StmtKind::Break | StmtKind::Continue => {}
        }
    }

    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Identifier(name) => {
                if let Some(var) = self.lookup(name) {
                    self.uses.insert(key(&expr.span, name), var);
                    // Declared before the lambda it's used in
                    if self.lambda_starts.last().is_some_and(|&start| var < start) {
                        self.exclude(var);
                    }
                }
            }
            // `&x`, also inside, keeps a reference into `x`
            ExprKind::Ref(inner) | ExprKind::SliceOf(inner) | ExprKind::Kept(inner) => {
                self.exclude_root(inner);
                self.expr(inner);
            }
            // Assigning to it after it moved would drop what's no longer there
            ExprKind::Assignment { lhs, rhs } => {
                if let Some(mut var) = root(lhs).and_then(|name| self.lookup(name)) {
                    self.assigned.insert(var);
                    while let Some(&root) = self.roots.get(&var) {
                        self.assigned.insert(root);
                        var = root;
                    }
                }
                self.expr(lhs);
                self.expr(rhs);
            }
            // The bindings of the arms look into the matched value
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for arm in arms {
                    self.scoped(|this| {
                        this.bindings(&arm.pattern, scrutinee);
                        this.block(&arm.block);
                    });
                }
            }
            // Its names are seen after it, like in the body of `if x is Some(v)`
            ExprKind::Is { value, pattern } => {
                self.expr(value);
                self.bindings(pattern, value);
            }
            ExprKind::If { condition, then_block, else_block } => {
                self.expr(condition);
                self.block(then_block);
                if let Some(else_block) = else_block {
                    self.block(else_block);
                }
            }
            // What a lambda uses is its own copy or used in place, either way not here
            ExprKind::Lambda { params, body, captures, .. } => {
                for (name, _) in captures {
                    if let Some(var) = self.lookup(name) {
                        self.exclude(var);
                    }
                }
                self.lambda_starts.push(self.next);
                self.scoped(|this| {
                    for param in params {
                        let var = this.declare(&param.name);
                        this.excluded.insert(var);
                    }
                    this.block(body);
                });
                self.lambda_starts.pop();
            }
            // A result that can point somewhere may point into what the call got
            ExprKind::FunctionCall { params, receiver, .. } => {
                if (self.holds_ref)(&expr.ty) {
                    for arg in params.iter().chain(receiver.as_deref()) {
                        self.exclude_root(arg);
                    }
                }
                if let Some(receiver) = receiver {
                    self.expr(receiver);
                }
                for param in params {
                    self.expr(param);
                }
            }
            ExprKind::Leave(stmt) => self.stmt(stmt),
            _ => for_each_child(expr, &mut |child| self.expr(child)),
        }
    }
}

/// Walks a function body from its end to its start, see the module.
struct Backwards<'a> {
    vars: &'a Vars,
    /// The variables whose last use moves them.
    candidates: HashSet<Var>,
    /// The candidates and the variables assigned to, whose last use is a copy
    /// nobody can tell apart from the original, see [`Resolver::assigned`].
    unread: HashSet<Var>,
    /// For each loop around, what's live at its start, where `continue` goes
    /// and which includes everything live after it, where `break` goes.
    loops: Vec<HashSet<Var>>,
    last_uses: Vec<Span>,
}

impl Backwards<'_> {
    fn stmts(&mut self, stmts: &mut [Stmt], live: &mut HashSet<Var>) {
        for stmt in stmts.iter_mut().rev() {
            self.stmt(stmt, live);
        }
    }

    fn block(&mut self, block: &mut Block, live: &mut HashSet<Var>) {
        if let Some(value) = &mut block.value {
            self.expr(value, live);
        }
        self.stmts(&mut block.stmts, live);
    }

    fn stmt(&mut self, stmt: &mut Stmt, live: &mut HashSet<Var>) {
        let span = stmt.span.clone();
        match &mut stmt.kind {
            StmtKind::Expression(expr) | StmtKind::Import(expr) => self.expr(expr, live),
            // Nothing runs after it
            StmtKind::Return(expr) => {
                live.clear();
                self.expr(expr, live);
            }
            // Before it the variable doesn't exist
            StmtKind::Instantiation { name, value, .. } => {
                if let Some(var) = self.vars.decls.get(&key(&span, name)) {
                    live.remove(var);
                }
                self.expr(value, live);
            }
            StmtKind::Destructure { names, value, .. } => {
                for name in names.iter() {
                    if let Some(var) = self.vars.decls.get(&key(&span, name)) {
                        live.remove(var);
                    }
                }
                self.expr(value, live);
            }
            // Without a match it goes to `otherwise`, which leaves
            StmtKind::Bind { value, otherwise, .. } => {
                if let Some(otherwise) = otherwise {
                    let mut other = live.clone();
                    self.block(otherwise, &mut other);
                    live.extend(other);
                }
                self.expr(value, live);
            }
            StmtKind::While { condition, body } => {
                // The next round uses again what the loop uses from around it. A variable
                // declared in it is a new one each round
                let mut used = HashSet::new();
                self.vars.in_expr(condition, &mut used);
                self.vars.in_stmts(body, &mut used);
                let declared_inside: HashSet<Var> = self.declared_in(body);
                let mut start: HashSet<Var> = live.clone();
                start.extend(used.into_iter().filter(|var| !declared_inside.contains(var)));

                self.loops.push(start.clone());
                let mut in_body = start.clone();
                self.stmts(body, &mut in_body);
                // After the condition comes the body or what follows the loop
                let mut before_condition = in_body;
                before_condition.extend(live.iter().copied());
                self.expr(condition, &mut before_condition);
                self.loops.pop();

                before_condition.extend(start);
                *live = before_condition;
            }
            StmtKind::Break | StmtKind::Continue => {
                if let Some(start) = self.loops.last() {
                    *live = start.clone();
                }
            }
            StmtKind::Declaration(_) => {}
        }
    }

    /// The variables `let` or `mut` declares in `stmts`, also nested.
    fn declared_in(&self, stmts: &[Stmt]) -> HashSet<Var> {
        let mut found = HashSet::new();
        let mut names = Vec::new();
        declarations(stmts, &mut names);
        for (span, name) in names {
            if let Some(var) = self.vars.decls.get(&key(&span, &name)) {
                found.insert(*var);
            }
        }
        found
    }

    fn expr(&mut self, expr: &mut Expr, live: &mut HashSet<Var>) {
        // A copy of the variable at its last use moves it instead
        if let ExprKind::FunctionCall { mangled: Some(mangled), receiver: Some(receiver), .. } = &mut expr.kind {
            if mangled == COPY {
                if let Some(var) = self.vars.used(receiver) {
                    if self.candidates.contains(&var) && !live.contains(&var) {
                        let place = std::mem::replace(&mut **receiver, Expr::new(ExprKind::Boolean(false), expr.span.clone()));
                        *expr = place;
                        self.last_uses.push(expr.span.clone());
                    } else if self.unread.contains(&var) && !live.contains(&var) {
                        self.last_uses.push(receiver.span.clone());
                    }
                    self.vars.mark_live(var, live);
                    return;
                }
            }
        }

        match &mut expr.kind {
            ExprKind::Identifier(_) => {
                if let Some(var) = self.vars.used(expr) {
                    // A struct without anything to count, used as a value, isn't
                    // copied by a `COPY`, but it isn't a copy anymore either
                    if self.unread.contains(&var) && !live.contains(&var) {
                        self.last_uses.push(expr.span.clone());
                    }
                    self.vars.mark_live(var, live);
                }
            }
            ExprKind::If { condition, then_block, else_block } => {
                let after = live.clone();
                self.block(then_block, live);
                let mut other = after;
                if let Some(else_block) = else_block {
                    self.block(else_block, &mut other);
                }
                live.extend(other);
                self.expr(condition, live);
            }
            ExprKind::Ternary { condition, then_value, else_value } => {
                let mut other = live.clone();
                self.expr(then_value, live);
                self.expr(else_value, &mut other);
                live.extend(other);
                self.expr(condition, live);
            }
            ExprKind::Match { scrutinee, arms } => {
                let after = live.clone();
                for arm in arms.iter_mut() {
                    let mut in_arm = after.clone();
                    self.block(&mut arm.block, &mut in_arm);
                    live.extend(in_arm);
                }
                self.expr(scrutinee, live);
            }
            ExprKind::Leave(stmt) => self.stmt(stmt, live),
            ExprKind::Lambda { body, .. } => self.vars.in_block(body, live),
            _ => {
                // The parts of one expression, like the arguments of a call, may run in
                // any order or not at all, like the right side of `&&`. A variable used
                // in more than one of them is live in each, so none of them moves it
                let mut parts: Vec<&mut Expr> = Vec::new();
                for_each_child_mut(expr, &mut |child| parts.push(child));
                if parts.len() == 1 {
                    self.expr(parts.pop().unwrap(), live);
                    return;
                }
                let used: Vec<HashSet<Var>> = parts.iter().map(|part| {
                    let mut used = HashSet::new();
                    self.vars.in_expr(part, &mut used);
                    used
                }).collect();
                let after = live.clone();
                for (i, part) in parts.into_iter().enumerate() {
                    let mut in_part = after.clone();
                    for (j, other) in used.iter().enumerate() {
                        if i != j {
                            in_part.extend(other.iter().copied());
                        }
                    }
                    self.expr(part, &mut in_part);
                    live.extend(in_part);
                }
            }
        }
    }
}

/// The variable the place `expr` starts at, like `a` of `a.b[1].c()`.
fn root(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Identifier(name) => Some(name),
        ExprKind::FieldAccess { object, .. } | ExprKind::Index { object, .. } => root(object),
        ExprKind::FunctionCall { receiver: Some(receiver), .. } => root(receiver),
        ExprKind::Deref(inner) | ExprKind::Ref(inner) | ExprKind::Kept(inner) | ExprKind::SliceOf(inner) => root(inner),
        ExprKind::Convert { value, .. } => root(value),
        _ => None,
    }
}

/// Calls `f` with each expression directly in `expr`, without the ones in its
/// blocks or patterns, in the order they're written.
fn for_each_child<'a>(expr: &'a Expr, f: &mut dyn FnMut(&'a Expr)) {
    match &expr.kind {
        ExprKind::Convert { value, .. } | ExprKind::EnumInit { value, .. } => f(value),
        ExprKind::SliceOf(inner) | ExprKind::Negation(inner) | ExprKind::Not(inner) | ExprKind::Unique(inner)
        | ExprKind::Shared(inner) | ExprKind::Deref(inner) | ExprKind::Kept(inner) | ExprKind::NewBuffer(inner)
        | ExprKind::Print(inner) | ExprKind::Ref(inner) => f(inner),
        ExprKind::Tuple(items) | ExprKind::SliceLiteral(items) | ExprKind::ArrayLiteral(items) => items.iter().for_each(f),
        ExprKind::Index { object, index } => {
            f(object);
            f(index);
        }
        ExprKind::Is { value, .. } => f(value),
        ExprKind::Ternary { condition, then_value, else_value } => {
            f(condition);
            f(then_value);
            f(else_value);
        }
        ExprKind::Assignment { lhs, rhs } | ExprKind::BinaryExpr { lhs, rhs, .. } => {
            f(lhs);
            f(rhs);
        }
        ExprKind::FieldAccess { object, .. } => f(object),
        ExprKind::FunctionCall { params, receiver, .. } => {
            if let Some(receiver) = receiver {
                f(receiver);
            }
            params.iter().for_each(f);
        }
        ExprKind::StructInit { fields, .. } => fields.iter().for_each(|(_, value)| f(value)),
        ExprKind::If { condition, .. } => f(condition),
        ExprKind::Match { scrutinee, .. } => f(scrutinee),
        ExprKind::Boolean(_) | ExprKind::CharLiteral(_) | ExprKind::FloatLiteral(_) | ExprKind::Identifier(_)
        | ExprKind::IntLiteral(_) | ExprKind::StringLiteral(_) | ExprKind::Leave(_) | ExprKind::ColonAccess { .. }
        | ExprKind::ModuleImport { .. } | ExprKind::Lambda { .. } => {}
    }
}

/// [`for_each_child`] for changing them.
fn for_each_child_mut<'a>(expr: &'a mut Expr, f: &mut dyn FnMut(&'a mut Expr)) {
    match &mut expr.kind {
        ExprKind::Convert { value, .. } | ExprKind::EnumInit { value, .. } => f(value),
        ExprKind::SliceOf(inner) | ExprKind::Negation(inner) | ExprKind::Not(inner) | ExprKind::Unique(inner)
        | ExprKind::Shared(inner) | ExprKind::Deref(inner) | ExprKind::Kept(inner) | ExprKind::NewBuffer(inner)
        | ExprKind::Print(inner) | ExprKind::Ref(inner) => f(inner),
        ExprKind::Tuple(items) | ExprKind::SliceLiteral(items) | ExprKind::ArrayLiteral(items) => items.iter_mut().for_each(f),
        ExprKind::Index { object, index } => {
            f(object);
            f(index);
        }
        ExprKind::Is { value, .. } => f(value),
        ExprKind::Ternary { condition, then_value, else_value } => {
            f(condition);
            f(then_value);
            f(else_value);
        }
        ExprKind::Assignment { lhs, rhs } | ExprKind::BinaryExpr { lhs, rhs, .. } => {
            f(lhs);
            f(rhs);
        }
        ExprKind::FieldAccess { object, .. } => f(object),
        ExprKind::FunctionCall { params, receiver, .. } => {
            if let Some(receiver) = receiver {
                f(receiver);
            }
            params.iter_mut().for_each(f);
        }
        ExprKind::StructInit { fields, .. } => fields.iter_mut().for_each(|(_, value)| f(value)),
        ExprKind::If { condition, .. } => f(condition),
        ExprKind::Match { scrutinee, .. } => f(scrutinee),
        ExprKind::Boolean(_) | ExprKind::CharLiteral(_) | ExprKind::FloatLiteral(_) | ExprKind::Identifier(_)
        | ExprKind::IntLiteral(_) | ExprKind::StringLiteral(_) | ExprKind::Leave(_) | ExprKind::ColonAccess { .. }
        | ExprKind::ModuleImport { .. } | ExprKind::Lambda { .. } => {}
    }
}

/// Adds the position and name of every variable `let` or `mut` declares in
/// `stmts`, also nested, to `found`.
fn declarations(stmts: &[Stmt], found: &mut Vec<(Span, String)>) {
    fn in_expr(expr: &Expr, found: &mut Vec<(Span, String)>) {
        match &expr.kind {
            ExprKind::If { condition, then_block, else_block } => {
                in_expr(condition, found);
                in_block(then_block, found);
                if let Some(else_block) = else_block {
                    in_block(else_block, found);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                in_expr(scrutinee, found);
                for arm in arms {
                    in_block(&arm.block, found);
                }
            }
            _ => for_each_child(expr, &mut |child| in_expr(child, found)),
        }
    }
    fn in_block(block: &Block, found: &mut Vec<(Span, String)>) {
        declarations(&block.stmts, found);
        if let Some(value) = &block.value {
            in_expr(value, found);
        }
    }
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::Instantiation { name, value, .. } => {
                found.push((stmt.span.clone(), name.clone()));
                in_expr(value, found);
            }
            StmtKind::Destructure { names, value, .. } => {
                found.extend(names.iter().map(|name| (stmt.span.clone(), name.clone())));
                in_expr(value, found);
            }
            StmtKind::Expression(expr) | StmtKind::Return(expr) => in_expr(expr, found),
            StmtKind::Bind { value, otherwise, .. } => {
                in_expr(value, found);
                if let Some(otherwise) = otherwise {
                    in_block(otherwise, found);
                }
            }
            StmtKind::While { condition, body } => {
                in_expr(condition, found);
                declarations(body, found);
            }
            StmtKind::Import(_) | StmtKind::Declaration(_) | StmtKind::Break | StmtKind::Continue => {}
        }
    }
}

/// Adds the names `pattern` binds to `names`.
fn pattern_names(pattern: &Pattern, names: &mut Vec<String>) {
    match pattern {
        Pattern::Literal(Expr { kind: ExprKind::Identifier(name), .. }) => names.push(name.clone()),
        Pattern::Literal(_) | Pattern::Wildcard => {}
        Pattern::EnumVariant { payload, .. } => {
            if let Some(payload) = payload {
                pattern_names(payload, names);
            }
        }
        Pattern::List { before, rest, after } => {
            for item in before.iter().chain(after) {
                pattern_names(item, names);
            }
            if let Some(binding) = rest.as_ref().and_then(|rest| rest.binding.clone()) {
                names.push(binding);
            }
        }
        Pattern::Tuple(items) | Pattern::Or(items) => {
            for item in items {
                pattern_names(item, names);
            }
        }
        Pattern::Mut(inner) => pattern_names(inner, names),
        Pattern::Fields { fields, .. } => {
            for (_, pattern, _) in fields {
                pattern_names(pattern, names);
            }
        }
    }
}
