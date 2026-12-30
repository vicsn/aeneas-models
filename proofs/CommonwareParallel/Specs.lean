import LawfulCheck.Spec
import CommonwareParallel.Fold

/-! # Specification completeness proofs for `Strategy::fold` of `Sequential`

Proves domain non-emptiness, domain coverage, existence, production conformance,
and a checked ambiguity witness (`Term.Identity` vs `Term.Reduce Term.Identity Term.Identity`
on empty `items`) showing that `is_fold_tree` intentionally permits multiple valid fold tree
shapes. Checked; nothing here is trusted. -/

namespace CommonwareParallel.Specs

open Aeneas Aeneas.Std Result
open LawfulSpec
open commonware_parallel lawful.laws.terms

private abbrev D := lawful.laws.terms.fold_domain
private abbrev Q := lawful.laws.terms.fold_allows
private abbrev R := lawful.laws.terms.fold_run

private def emptyInput : lawful.laws.inputs.SequentialFoldIsFoldTree :=
  { items := alloc.vec.Vec.new Std.U64 }

theorem nonempty_domain : DomainNonEmpty D := by
  exact ⟨emptyInput, rfl⟩

theorem clause_nonvacuous_0 : ClauseNonVacuous D D := by
  exact ⟨emptyInput, rfl, rfl⟩

theorem domain_coverage : DomainCoverage D [(D, Q)] :=
  domainCoverage_single D Q

theorem conformance : Conformance D R [(D, Q)] := by
  intro input _
  obtain ⟨e, he, hs⟩ := parallel_fold.segment_end_prefix (alloc.vec.Vec.deref input.items)
    (alloc.vec.Vec.deref input.items).val.length (Nat.le_refl _)
  have hloop := parallel_fold.fold_loop_eq (alloc.vec.Vec.deref input.items) _ 0 Term.Identity rfl
  have htree := parallel_fold.tree_end_eq_segment_end
    (parallel_fold.folded Term.Identity (alloc.vec.Vec.deref input.items).val)
    (alloc.vec.Vec.deref input.items) 0#usize
    (parallel_fold.folded_ne_reduce _ Term.Identity (by intro a b; simp))
  simp only [List.take_length] at hs
  simp only [List.drop_zero] at hloop
  refine ⟨parallel_fold.folded Term.Identity (alloc.vec.Vec.deref input.items).val, ?_, trivial, ?_⟩
  · unfold R lawful.laws.terms.fold_run Sequential.Insts.Commonware_parallelStrategy.fold
    simp [core.slice.Slice.iter, P.Insts.CoreOpsFunctionFnTupleTerm.call,
      Strategy.fold.closure.Insts.CoreOpsFunctionFnTupleTuple.call,
      lawful.laws.terms.identity, hloop]
  · intro c hc _
    simp only [List.mem_singleton] at hc
    subst hc
    unfold EvalTrue Q lawful.laws.terms.fold_allows lawful.laws.terms.is_fold_tree
    simp [htree, hs]
    scalar_tac

theorem existence : Existence D [(D, Q)] :=
  existence_of_conformance conformance

/-- Checked ambiguity witness: for empty `items`, both `Term.Identity` and
`Term.Reduce Term.Identity Term.Identity` are valid fold trees, and they are distinct. -/
theorem ambiguous : Ambiguous D [(D, Q)] Eq := by
  refine ⟨emptyInput, Term.Identity, Term.Reduce Term.Identity Term.Identity,
    rfl, trivial, trivial, ?_, ?_, by intro h; cases h⟩
  · intro c hc _
    simp only [List.mem_singleton] at hc
    subst hc
    unfold EvalTrue Q lawful.laws.terms.fold_allows lawful.laws.terms.is_fold_tree
    unfold lawful.laws.terms.tree_end lawful.laws.terms.segment_end
    simp [emptyInput, alloc.vec.Vec.new, alloc.vec.Vec.deref]
    rfl
  · intro c hc _
    simp only [List.mem_singleton] at hc
    subst hc
    unfold EvalTrue Q lawful.laws.terms.fold_allows lawful.laws.terms.is_fold_tree
    unfold lawful.laws.terms.tree_end
    unfold lawful.laws.terms.tree_end
    unfold lawful.laws.terms.segment_end
    simp [emptyInput, alloc.vec.Vec.new, alloc.vec.Vec.deref]
    rfl

end CommonwareParallel.Specs
