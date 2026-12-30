import LawfulCheck.Auto
import LawfulCheck.Contract
import CommonwareParallel.Gen.Funs
import CommonwareParallel.Fold

-- Method contract for `Sequential::fold` on singleton inputs (chained preconditions + setup call).

open Aeneas Aeneas.Std Result
open commonware_parallel

set_option maxHeartbeats 1000000 in
theorem commonware_parallel.lawful.laws.terms.contract_fold_singleton.holds :
    law% commonware_parallel.lawful.laws.terms.contract_fold_singleton := by
  intro items
  unfold lawful.laws.terms.contract_fold_singleton
  simp [alloc.vec.Vec.is_empty]
  intro _ _
  have hmain := parallel_fold.sequential_fold_is_fold_tree_true
    { items := items }
  unfold lawful.laws.sequential_fold_is_fold_tree
    lawful.laws.terms.fold_domain
    lawful.laws.terms.fold_run
    lawful.laws.terms.fold_allows at hmain
  simpa using hmain

@[step] theorem commonware_parallel.lawful.laws.terms.contract_fold_singleton.spec :
    contract_spec% commonware_parallel.lawful.laws.terms.contract_fold_singleton := by
  contract_spec_of commonware_parallel.lawful.laws.terms.contract_fold_singleton.holds
