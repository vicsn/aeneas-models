//! The model of `num-traits` against `num-traits` 0.2.19.

use proptest::prelude::*;

proptest! {
    #[test]
    fn u32_conversions(n in any::<u32>()) {
        use num_traits::ToPrimitive as Real;
        use num_traits_model::ToPrimitive as Model;
        prop_assert_eq!(Real::to_i64(&n), Model::to_i64(&n));
        prop_assert_eq!(Real::to_u64(&n), Model::to_u64(&n));
        prop_assert_eq!(Real::to_u32(&n), Model::to_u32(&n));
        prop_assert_eq!(Real::to_usize(&n), Model::to_usize(&n));
    }

    #[test]
    fn u64_conversions(n in prop_oneof![any::<u64>(), 0u64..=(u32::MAX as u64 + 2)]) {
        use num_traits::ToPrimitive as Real;
        use num_traits_model::ToPrimitive as Model;
        prop_assert_eq!(Real::to_i64(&n), Model::to_i64(&n));
        prop_assert_eq!(Real::to_u64(&n), Model::to_u64(&n));
        prop_assert_eq!(Real::to_u32(&n), Model::to_u32(&n));
        prop_assert_eq!(Real::to_usize(&n), Model::to_usize(&n));
    }
}
