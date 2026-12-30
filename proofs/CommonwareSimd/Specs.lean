import LawfulCheck.Spec
import CommonwareSimd.XorOne

/-! # Specification completeness proofs for `XorOne` on `EmulatedScalar`

Proves domain non-emptiness, clause non-vacuity, domain coverage, existence,
unambiguity, and production conformance for `xor_one_functional_contract`,
whose postcondition `outcome == (input.value ^ 1)` is independent of the
`EmulatedScalar` implementation. Checked; nothing here is trusted. -/

namespace CommonwareSimd.Specs

open Aeneas Aeneas.Std Result
open LawfulSpec
open commonware_simd

private abbrev D := lawful.laws.terms.xor_one_domain
private abbrev Q := lawful.laws.terms.xor_one_allows
private noncomputable abbrev R := lawful.laws.terms.xor_one_run

theorem nonempty_domain : DomainNonEmpty D := by
  exact ⟨{ value := 0#u32 }, rfl⟩

theorem clause_nonvacuous_0 : ClauseNonVacuous D D := by
  exact ⟨{ value := 0#u32 }, rfl, rfl⟩

theorem domain_coverage : DomainCoverage D [(D, Q)] :=
  domainCoverage_single D Q

theorem conformance : Conformance D R [(D, Q)] := by
  intro input _
  have hrun := simd_xor_one.xor_one_run_eq input
  refine ⟨input.value ^^^ 1#u32, hrun, trivial, ?_⟩
  intro c hc _
  simp only [List.mem_singleton] at hc
  subst hc
  unfold EvalTrue Q lawful.laws.terms.xor_one_allows
  simp [lift]

theorem existence : Existence D [(D, Q)] :=
  existence_of_conformance conformance

theorem unambiguous : Unambiguous D [(D, Q)] Eq := by
  apply unambiguous_of_eq_fn (fun input => input.value ^^^ 1#u32)
  intro input y hx _ ha
  have hq := ha (D, Q) (by simp) hx
  unfold EvalTrue Q lawful.laws.terms.xor_one_allows at hq
  simp [lift] at hq
  exact hq

/-- Modular `@[step]` spec bridged directly from `conformance` via `Conformance.step`. -/
@[step] theorem xor_one_run_step (input : lawful.laws.inputs.XorOneConsistent)
    (hx : EvalTrue (D input)) :
    R input ⦃ y => True ∧ ClausesAllow [(D, Q)] input y ⦄ :=
  conformance.step input hx

/-- Behavioral refinement: the exact spec `out == value ^ 1` refines the weaker involution
super-spec `(out ^ 1) == value`, automatically discharging the super-spec's `Conformance`. -/
private def weakInvolutionAllows (input : lawful.laws.inputs.XorOneConsistent)
    (out : Std.U32) : Result Bool :=
  ok ((out ^^^ 1#u32) == input.value)

theorem refines_involution :
    Refines D [(D, weakInvolutionAllows)] D [(D, Q)] := by
  constructor
  · intro _ h; exact h
  · intro input y hx ha c hc hg
    simp only [List.mem_singleton] at hc
    subst hc
    have hq := ha (D, Q) (by simp) hx
    unfold EvalTrue Q lawful.laws.terms.xor_one_allows at hq
    simp [lift] at hq
    subst hq
    unfold EvalTrue weakInvolutionAllows
    have hxor : (input.value ^^^ 1#u32) ^^^ 1#u32 = input.value := by
      cases hval : input.value with | mk bv =>
      change UScalar.mk ((bv ^^^ (1#u32).bv) ^^^ (1#u32).bv) = UScalar.mk bv
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    simp [hxor]

theorem involution_conformance :
    Conformance D R [(D, weakInvolutionAllows)] :=
  refines_involution.conformance conformance

end CommonwareSimd.Specs
