//! Model of `bytes` 1.12.1: safe Rust with the paths and signatures of the crate.

#![forbid(unsafe_code)]

pub mod buf;
pub use crate::buf::{Buf, BufMut};

mod bytes;
mod bytes_mut;
pub use crate::bytes::Bytes;
pub use crate::bytes_mut::BytesMut;

/// `src/lib.rs`: the error of a read past the end of a buffer.
#[derive(PartialEq, Eq)]
pub struct TryGetError {
    pub requested: usize,
    pub available: usize,
}

/// `src/lib.rs`: panics on a read past the end of a buffer.
#[cold]
fn panic_advance(error_info: &TryGetError) -> ! {
    let _ = error_info;
    panic!("advance out of bounds")
}
