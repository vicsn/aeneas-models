import LawfulCheck.Auto
import LawfulCheck.Contract
import CommonwareCryptographyCrc.Gen.Funs

-- Method contract for `commonware_cryptography_crc::crc32c::portable` on empty slices.

open Aeneas Aeneas.Std Result
open commonware_cryptography_crc

set_option maxHeartbeats 1000000 in
theorem commonware_cryptography_crc.crc32c.lawful.laws.terms.contract_portable_empty.holds :
    law% commonware_cryptography_crc.crc32c.lawful.laws.terms.contract_portable_empty := by
  intro crc data
  unfold crc32c.lawful.laws.terms.contract_portable_empty
  simp [core.slice.Slice.is_empty]
  intro hnil
  unfold crc32c.portable
  simp [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    core.slice.Slice.iter]
  rw [crc32c.portable_loop]
  simp [core.slice.iter.IteratorSliceIter.next, hnil]

@[step] theorem commonware_cryptography_crc.crc32c.lawful.laws.terms.contract_portable_empty.spec :
    contract_spec% commonware_cryptography_crc.crc32c.lawful.laws.terms.contract_portable_empty := by
  contract_spec_of commonware_cryptography_crc.crc32c.lawful.laws.terms.contract_portable_empty.holds
