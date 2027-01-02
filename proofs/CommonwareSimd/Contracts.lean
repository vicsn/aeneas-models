import LawfulCheck.Auto
import LawfulCheck.Contract
import CommonwareSimd.Gen.Funs
import CommonwareSimd.XorOne

-- Method contract for public `commonware_simd::dispatch(XorOne(value))`.

open Aeneas Aeneas.Std Result
open commonware_simd

set_option maxHeartbeats 1000000 in
theorem commonware_simd.lawful.laws.terms.contract_dispatch_xor_one.holds :
    law% commonware_simd.lawful.laws.terms.contract_dispatch_xor_one := by
  intro value
  unfold lawful.laws.terms.contract_dispatch_xor_one dispatch
  have hrun := simd_xor_one.xor_one_run_eq { value := value }
  unfold lawful.laws.terms.xor_one_run at hrun
  dsimp only [lawful.laws.terms.XorOne.Insts.Commonware_simdCoreOperationSU32Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table]
  unfold lawful.laws.terms.XorOne.Insts.Commonware_simdCoreOperationSU32Clause0_U32x4Clause0_U8Clause0_U16Clause0_U32Clause0_U64Clause0_U8Table.portable
  rw [hrun]
  simp [lift]

@[step] theorem commonware_simd.lawful.laws.terms.contract_dispatch_xor_one.spec :
    contract_spec% commonware_simd.lawful.laws.terms.contract_dispatch_xor_one := by
  contract_spec_of commonware_simd.lawful.laws.terms.contract_dispatch_xor_one.holds

set_option maxHeartbeats 1000000 in
theorem commonware_simd.lawful.laws.terms.contract_xor_one.holds :
    law% commonware_simd.lawful.laws.terms.contract_xor_one := by
  intro input
  unfold lawful.laws.terms.contract_xor_one
    lawful.laws.terms.xor_one_domain lawful.laws.terms.xor_one_allows
  simp [simd_xor_one.xor_one_run_eq input, lift]

@[step] theorem commonware_simd.lawful.laws.terms.contract_xor_one.spec :
    contract_spec% commonware_simd.lawful.laws.terms.contract_xor_one := by
  contract_spec_of commonware_simd.lawful.laws.terms.contract_xor_one.holds
