import LawfulCheck.Check
import CommonwareSimd.XorOne

/-! # The theorems that `#check_laws` requires

`xor_one_consistent.holds` from `simd_xor_one.xor_one_consistent_true`. Checked; nothing here
is trusted. -/

namespace commonware_simd.lawful.laws

theorem xor_one_consistent.holds : law% xor_one_consistent :=
  simd_xor_one.xor_one_consistent_true

theorem xor_one_functional_contract.holds : law% xor_one_functional_contract :=
  simd_xor_one.xor_one_functional_contract_true

end commonware_simd.lawful.laws
