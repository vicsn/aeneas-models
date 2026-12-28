import LawfulCheck.Check
import CommonwareCryptographyTree.Across
import CommonwareCryptographyTree.Many

/-! # The theorems that `#check_laws` requires

`<law>.holds` for each law about hashing BLAKE3 trees across a strategy, from the theorems
`<law>_true` of `Across.lean` and `Many.lean`. Checked; nothing here is trusted. Like
`Check.lean`, which it imports, this file is not a module. -/

namespace commonware_cryptography.blake3.tree.lawful.laws

theorem hash_across_is_blake3.holds : law% hash_across_is_blake3 := by
  intros; apply Blake3Tree.hash_across_is_blake3_true

theorem hash_many_is_blake3.holds : law% hash_many_is_blake3 := by
  intros; apply Blake3Tree.hash_many_is_blake3_true

end commonware_cryptography.blake3.tree.lawful.laws
