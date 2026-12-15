use serde::Serialize;

#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct Span {
    pub line: usize,
    pub col: usize,
    pub len: usize
}
