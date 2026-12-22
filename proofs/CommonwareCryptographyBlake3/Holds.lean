import LawfulCheck.Check
import CommonwareCryptographyBlake3.Claims

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim about BLAKE3, from the theorem `<claim>_true` of `Claims.lean`.
Checked; nothing here is trusted. -/

namespace commonware_cryptography_blake3.formal.claims

theorem hash_is_blake3.holds : claim% hash_is_blake3 :=
  Blake3.hash_is_blake3_true

theorem keyed_hash_is_blake3.holds : claim% keyed_hash_is_blake3 :=
  Blake3.keyed_hash_is_blake3_true

theorem streaming_is_blake3.holds : claim% streaming_is_blake3 :=
  Blake3.streaming_is_blake3_true

theorem subtree_is_blake3.holds : claim% subtree_is_blake3 :=
  Blake3.subtree_is_blake3_true

theorem merge_is_blake3.holds : claim% merge_is_blake3 :=
  Blake3.merge_is_blake3_true

end commonware_cryptography_blake3.formal.claims
