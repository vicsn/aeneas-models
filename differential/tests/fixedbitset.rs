//! The model of `fixedbitset` against `fixedbitset` 0.5.7.

use proptest::prelude::*;
use std::panic::{catch_unwind, AssertUnwindSafe};

#[derive(Clone, Debug)]
enum Op {
    Grow(usize),
    Set(usize, bool),
    Clear,
}

fn op() -> impl Strategy<Value = Op> {
    prop_oneof![
        (0usize..200).prop_map(Op::Grow),
        (0usize..200, any::<bool>()).prop_map(|(bit, enabled)| Op::Set(bit, enabled)),
        Just(Op::Clear),
    ]
}

proptest! {
    #[test]
    fn operations(ops in proptest::collection::vec(op(), 0..40)) {
        let mut real = fixedbitset::FixedBitSet::new();
        let mut model = fixedbitset_model::FixedBitSet::new();
        for op in ops {
            let (a, b) = match op {
                Op::Grow(bits) => {
                    real.grow(bits);
                    model.grow(bits);
                    (true, true)
                }
                Op::Set(bit, enabled) => (
                    catch_unwind(AssertUnwindSafe(|| real.set(bit, enabled))).is_ok(),
                    catch_unwind(AssertUnwindSafe(|| model.set(bit, enabled))).is_ok(),
                ),
                Op::Clear => {
                    real.clear();
                    model.clear();
                    (true, true)
                }
            };
            prop_assert_eq!(a, b);
            prop_assert_eq!(real.len(), model.len());
            for bit in 0..210 {
                prop_assert_eq!(real[bit], model[bit]);
                prop_assert_eq!(real.contains(bit), model.contains(bit));
            }
        }
    }
}
