import LawfulCheck.Check
import CommonwareSimd.XorOne

/-! # The theorems that `#check_claims` requires

`xor_one_consistent.holds` from `simd_xor_one.xor_one_consistent_true`. Checked; nothing here
is trusted. -/

namespace commonware_simd.formal.claims

theorem xor_one_consistent.holds : claim% xor_one_consistent :=
  simd_xor_one.xor_one_consistent_true

end commonware_simd.formal.claims
