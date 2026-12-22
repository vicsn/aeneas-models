import LawfulCheck.Check
import CommonwareCryptography.Blake3Tree.Across

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for the claim about hashing BLAKE3 trees across a strategy, from the theorem
`<claim>_true` of `Across.lean`. Checked; nothing here is trusted. Like
`Check.lean`, which it imports, this file is not a module. -/

namespace commonware_cryptography.blake3.tree.formal.claims

theorem hash_across_is_blake3.holds : claim% hash_across_is_blake3 := by
  intros; apply Blake3Tree.hash_across_is_blake3_true

end commonware_cryptography.blake3.tree.formal.claims
