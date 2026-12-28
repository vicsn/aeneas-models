import LawfulCheck.Check
import CommonwareParallel.Fold

/-! # The theorems that `#check_laws` requires

`<law>.holds` for each law about `Strategy::fold`, from the theorem `<law>_true` of
`Fold.lean`. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this file is
not a module. -/

namespace commonware_parallel.lawful.laws

theorem sequential_fold_is_fold_tree.holds : law% sequential_fold_is_fold_tree :=
  parallel_fold.sequential_fold_is_fold_tree_true

end commonware_parallel.lawful.laws
