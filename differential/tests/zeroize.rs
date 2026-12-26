//! The model of `zeroize` against `zeroize` 1.9.0.

use proptest::prelude::*;
use std::mem::MaybeUninit;
use std::panic::{catch_unwind, AssertUnwindSafe};
use zeroize::Zeroize as Real;
use zeroize_model::Zeroize as Model;

/// Zeroes clones of a value with the crate and with its model, and returns both.
fn both<T: Clone + Real + Model>(value: &T) -> (T, T) {
    let (mut real, mut model) = (value.clone(), value.clone());
    Real::zeroize(&mut real);
    Model::zeroize(&mut model);
    (real, model)
}

proptest! {
    #[test]
    fn scalars(a: u8, b: i16, c: u32, d: i64, e: u128, f: usize, g: bool, h: char, i: f64) {
        let (real, model) = both(&a); prop_assert_eq!(real, model);
        let (real, model) = both(&b); prop_assert_eq!(real, model);
        let (real, model) = both(&c); prop_assert_eq!(real, model);
        let (real, model) = both(&d); prop_assert_eq!(real, model);
        let (real, model) = both(&e); prop_assert_eq!(real, model);
        let (real, model) = both(&f); prop_assert_eq!(real, model);
        let (real, model) = both(&g); prop_assert_eq!(real, model);
        let (real, model) = both(&h); prop_assert_eq!(real, model);
        let (real, model) = both(&i); prop_assert_eq!(real.to_bits(), model.to_bits());
        let (real, model) = both(&std::num::Wrapping(c)); prop_assert_eq!(real, model);
    }

    #[test]
    fn arrays(a: [u8; 32], b: [[u16; 3]; 4]) {
        let (real, model) = both(&a); prop_assert_eq!(real, model);
        let (real, model) = both(&b); prop_assert_eq!(real, model);
    }

    #[test]
    fn options(a: Option<u32>, b: Option<[u8; 5]>) {
        let (real, model) = both(&a); prop_assert_eq!(real, model);
        let (real, model) = both(&b); prop_assert_eq!(real, model);
    }

    #[test]
    fn vectors(a: Vec<u8>, b: Vec<Vec<u32>>) {
        let (real, model) = both(&a); prop_assert_eq!(real, model);
        let (real, model) = both(&b); prop_assert_eq!(real, model);
        let (real, model) = both(&a.into_boxed_slice()); prop_assert_eq!(real, model);
    }

    #[test]
    fn slices(a: Vec<u32>) {
        let (mut real, mut model) = (a.clone(), a);
        Real::zeroize(real.as_mut_slice());
        Model::zeroize(model.as_mut_slice());
        prop_assert_eq!(real, model);
    }

    #[test]
    fn uninitialized(a: Vec<u32>, b: u64) {
        let (mut real, mut model): (Vec<_>, Vec<_>) =
            a.iter().map(|x| (MaybeUninit::new(*x), MaybeUninit::new(*x))).unzip();
        Real::zeroize(real.as_mut_slice());
        Model::zeroize(model.as_mut_slice());
        prop_assert_eq!(real.len(), model.len());
        // SAFETY: both hold zeros.
        let read = |x: &MaybeUninit<u32>| unsafe { x.assume_init() };
        prop_assert!(real.iter().zip(&model).all(|(x, y)| read(x) == read(y)));
        let (mut real, mut model) = (MaybeUninit::new(b), MaybeUninit::new(b));
        Real::zeroize(&mut real);
        Model::zeroize(&mut model);
        // SAFETY: both hold zeros.
        prop_assert_eq!(unsafe { real.assume_init() }, unsafe { model.assume_init() });
    }

    #[test]
    fn zeroizing(a: [u8; 16]) {
        let (mut real, mut model) = (zeroize::Zeroizing::new(a), zeroize_model::Zeroizing::from(a));
        prop_assert_eq!(*real, *model);
        real[0] ^= 1;
        model[0] ^= 1;
        prop_assert_eq!(*real, *model);
        Real::zeroize(&mut real);
        Model::zeroize(&mut model);
        prop_assert_eq!(*real, *model);
    }
}

/// Slices of values without a size may be longer than `isize::MAX`: both panic. The bytes of a slice of
/// `MaybeUninit` always fit.
#[test]
fn long_slices() {
    let long = isize::MAX as usize + 1;
    let panics = |f: &dyn Fn()| catch_unwind(AssertUnwindSafe(f)).is_err();
    for length in [0, 1] {
        assert!(!panics(&|| Real::zeroize(vec![(); length].as_mut_slice())));
        assert!(!panics(&|| Model::zeroize(vec![(); length].as_mut_slice())));
    }
    assert!(panics(&|| Real::zeroize(vec![(); long].as_mut_slice())));
    assert!(panics(&|| Model::zeroize(vec![(); long].as_mut_slice())));
    let mut uninitialized = vec![MaybeUninit::<()>::uninit(); 3];
    Real::zeroize(uninitialized.as_mut_slice());
    Model::zeroize(uninitialized.as_mut_slice());
}
