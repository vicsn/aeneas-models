//! Model of `zeroize` 1.9.0: zeroing a value sets it to its default.
//!
//! The real crate writes with `volatile` operations, followed by a barrier, so that the compiler keeps the
//! writes. This changes no value that safe code can read, so the model writes with plain assignments.
//! It has the implementations below. Those that it lacks stay as in the crate.

#![forbid(unsafe_code)]

use std::marker::{PhantomData, PhantomPinned};
use std::mem::MaybeUninit;
use std::num;
use std::ops;
use std::slice::IterMut;

/// A value that can be zeroed.
pub trait Zeroize {
    fn zeroize(&mut self);
}

/// A type that is zeroed when it is dropped.
pub trait ZeroizeOnDrop {}

/// A type whose default is made of zeros.
pub trait DefaultIsZeroes: Copy + Default + Sized {}

impl<Z> Zeroize for Z
where
    Z: DefaultIsZeroes,
{
    fn zeroize(&mut self) {
        *self = Z::default();
    }
}

macro_rules! impl_zeroize_with_default {
    ($($type:ty),+) => {
        $(impl DefaultIsZeroes for $type {})+
    };
}

#[rustfmt::skip]
impl_zeroize_with_default! {
    PhantomPinned, (), bool, char,
    f32, f64,
    i8, i16, i32, i64, i128, isize,
    u8, u16, u32, u64, u128, usize
}

impl<Z> Zeroize for num::Wrapping<Z>
where
    Z: Zeroize,
{
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl<Z, const N: usize> Zeroize for [Z; N]
where
    Z: Zeroize,
{
    fn zeroize(&mut self) {
        self.iter_mut().zeroize();
    }
}

impl<Z> Zeroize for IterMut<'_, Z>
where
    Z: Zeroize,
{
    fn zeroize(&mut self) {
        for elem in self {
            elem.zeroize();
        }
    }
}

impl<Z> Zeroize for Option<Z>
where
    Z: Zeroize,
{
    fn zeroize(&mut self) {
        if let Some(value) = self {
            value.zeroize();
        }
        *self = None;
    }
}

impl<Z> Zeroize for MaybeUninit<Z> {
    fn zeroize(&mut self) {
        *self = MaybeUninit::zeroed();
    }
}

/// The real crate checks that the size of the slice in bytes fits in an `isize`, which holds for every
/// slice.
impl<Z> Zeroize for [MaybeUninit<Z>] {
    fn zeroize(&mut self) {
        for elem in self.iter_mut() {
            *elem = MaybeUninit::zeroed();
        }
    }
}

/// Panics if the slice has more than `isize::MAX` elements, which only happens when their size is 0.
impl<Z> Zeroize for [Z]
where
    Z: DefaultIsZeroes,
{
    fn zeroize(&mut self) {
        assert!(self.len() <= isize::MAX as usize);
        for elem in self.iter_mut() {
            *elem = Z::default();
        }
    }
}

impl<Z> Zeroize for PhantomData<Z> {
    fn zeroize(&mut self) {}
}

impl<Z> Zeroize for Vec<Z>
where
    Z: Zeroize,
{
    fn zeroize(&mut self) {
        self.iter_mut().zeroize();
        self.clear();
    }
}

impl<Z> Zeroize for Box<[Z]>
where
    Z: Zeroize,
{
    fn zeroize(&mut self) {
        self.iter_mut().zeroize();
    }
}

/// A value that is zeroed when it is dropped.
#[derive(Debug, Default, Eq, PartialEq)]
#[repr(transparent)]
pub struct Zeroizing<Z: Zeroize + ?Sized>(Z);

impl<Z> Zeroizing<Z>
where
    Z: Zeroize,
{
    pub fn new(value: Z) -> Self {
        Self(value)
    }
}

impl<Z> From<Z> for Zeroizing<Z>
where
    Z: Zeroize,
{
    fn from(value: Z) -> Zeroizing<Z> {
        Zeroizing(value)
    }
}

impl<Z> ops::Deref for Zeroizing<Z>
where
    Z: Zeroize + ?Sized,
{
    type Target = Z;

    fn deref(&self) -> &Z {
        &self.0
    }
}

impl<Z> ops::DerefMut for Zeroizing<Z>
where
    Z: Zeroize + ?Sized,
{
    fn deref_mut(&mut self) -> &mut Z {
        &mut self.0
    }
}

impl<Z> Zeroize for Zeroizing<Z>
where
    Z: Zeroize + ?Sized,
{
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl<Z> Drop for Zeroizing<Z>
where
    Z: Zeroize + ?Sized,
{
    fn drop(&mut self) {
        self.0.zeroize();
    }
}
