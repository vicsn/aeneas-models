import Commonware.Runtime.ClosureCounterexamples
import CommonwareStorageCreation.Gen.Funs
import LawfulCheck.Check

namespace Closure

open Commonware.Runtime
open commonware_storage.metadata.lawful
open scoped Classical

/-- The completion oracle's in-flight list and the marked requests left at
the crash are independent arguments of the PR theorem. -/
structure Step where
  req : Request
  mark : Nat
  fate : Option Nat
  inflight : List Request
  choice : Nat → Nat
  rest : List (Request × Nat)

noncomputable def model : environment.model.Completion Step Disk where
  well_formed _ d := .ok (decide d.WellFormed)
  stays_within s d := .ok (decide (d.StaysWithin s.req s.fate s.choice (s.rest.map (·.1))))
  complete s d := .ok (d.complete s.req s.mark s.fate s.inflight s.choice).2.1
  crash_state s d pending candidate :=
    .ok (decide (d.crashStates (if pending then (s.req, s.mark) :: s.rest else s.rest) candidate))

/-- Characterize the generated Rust control flow independently of the closure theorem. -/
theorem verdict (d : Disk) (s : Step) (candidate : Disk) :
    laws.completion_preserves_crash_states model ⟨d, s, candidate⟩ = .ok true ↔
      (d.WellFormed → d.StaysWithin s.req s.fate s.choice (s.rest.map (·.1)) →
        (d.complete s.req s.mark s.fate s.inflight s.choice).2.1.crashStates s.rest candidate →
        d.crashStates ((s.req, s.mark) :: s.rest) candidate) := by
  simp [laws.completion_preserves_crash_states, model]

end Closure

namespace commonware_storage.metadata.lawful.laws

open Commonware.Runtime

theorem completion_preserves_crash_states.holds (input : inputs.Crash Disk Closure.Step) :
    completion_preserves_crash_states Closure.model input = .ok true := by
  obtain ⟨d, s, candidate⟩ := input
  apply (Closure.verdict d s candidate).mpr
  intro wf within after
  exact Disk.complete_crashStates_subset wf s.req s.mark s.fate s.inflight s.choice s.rest within after

end commonware_storage.metadata.lawful.laws

namespace Closure

open Commonware.Runtime commonware_storage.metadata.lawful

/-- Ignoring StaysWithin lets an outstanding write use a handle before open returns. -/
theorem rejects_unguarded :
    ∃ candidate : Disk, laws.completion_preserves_crash_states
      { model with stays_within := fun _ _ => .ok true }
      ⟨Disk.empty, ⟨.open "p" #[0] 0 0, 0, none, [], fun _ => 0, [(.write 0 0 #[1] false, 0)]⟩,
        candidate⟩ = .ok false := by
  obtain ⟨candidate, after, before⟩ := Disk.closure_fails_open_before_write
  exact ⟨candidate, by
    simp [laws.completion_preserves_crash_states, model, Disk.WellFormed.empty, after, before]⟩

#print axioms rejects_unguarded

end Closure
