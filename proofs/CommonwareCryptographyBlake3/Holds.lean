import LawfulCheck.Check
import CommonwareCryptographyBlake3.Laws

/-! # The theorems that `#check_laws` requires

`<law>.holds` for each law about BLAKE3, from the theorem `<law>_true` of `Laws.lean`.
Checked; nothing here is trusted. -/

namespace commonware_cryptography_blake3.lawful.laws

theorem hash_is_blake3.holds : law% hash_is_blake3 :=
  Blake3.hash_is_blake3_true

theorem keyed_hash_is_blake3.holds : law% keyed_hash_is_blake3 :=
  Blake3.keyed_hash_is_blake3_true

theorem streaming_is_blake3.holds : law% streaming_is_blake3 :=
  Blake3.streaming_is_blake3_true

theorem subtree_is_blake3.holds : law% subtree_is_blake3 :=
  Blake3.subtree_is_blake3_true

theorem merge_is_blake3.holds : law% merge_is_blake3 :=
  Blake3.merge_is_blake3_true

end commonware_cryptography_blake3.lawful.laws
