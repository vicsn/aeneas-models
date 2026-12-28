module
public import CommonwareCryptography.Sake.Completion
public import CommonwareCryptography.Sake.Kex

/-! # Which signatures an honest identity verifies

States what an honest identity's `verify` accepts and what `signed_against` of
`cryptography/src/handshake/sake/lawful/environment/extract.rs` returns, for the laws about
versions and encodings. Checked; nothing here is trusted. -/

namespace commonware_cryptography.handshake.sake.lawful
open Aeneas Aeneas.Std
open lawful.environment.model.symbolic lawful.laws.attacker lawful.environment.model.instance lawful.environment.model.trace lawful.environment.harness lawful.environment.extract
@[expose] public section

variable {H D : Type _} {HI : commonware_cryptography.lawful.environment.Hash H Term D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}
  {K : Type _} {KI : lawful.environment.rules.Exchange K Term Term Std.Usize} {k : K}

/-- An honest identity verifies only a signature of its key, over a term whose digest has the
bytes of the transcript's. -/
theorem hverifies_identity {law : Lawful HI A h} {p : Std.U64} {transcript signature : Term}
    (hv : hverifies law (.Identity (.Key p)) transcript signature = true) :
    ∃ m, signature = .Signature (.Key p) m ∧ viewF law m = viewF law transcript := by
  cases signature <;> simp [hverifies] at hv
  obtain ⟨rfl, hv⟩ := hv
  exact ⟨_, rfl, hv⟩

/-- `signed_against` as a function on terms. -/
def signedAgainst (s t : Term) : Option (commonware_cryptography.lawful.environment.Collision Term) :=
  match s with
  | .Signature _ m => some { a := m, b := t }
  | _ => none

theorem signed_against_eq (s t : Term) :
    signed_against s t = RustM.ok (signedAgainst s t) := by
  cases s <;> simp [signed_against, signedAgainst]

end
end commonware_cryptography.handshake.sake.lawful
