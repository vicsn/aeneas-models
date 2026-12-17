//! Model of `num-traits` 0.2.19: the conversions of `cast::ToPrimitive` between integers.
//!
//! Assumes a 64-bit target: `usize` has 64 bits.

#![forbid(unsafe_code)]

pub mod cast;
pub use crate::cast::ToPrimitive;
