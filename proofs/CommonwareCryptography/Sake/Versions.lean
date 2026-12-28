module
public import CommonwareCryptography.Sake.Sanity

/-! # Versions do not mix

Proves `listener_rejects_other_version` and `dialer_rejects_other_version` of
`cryptography/src/handshake/sake/lawful/laws.rs`: a peer of one version accepts a message of
the other only on a collision of the hash. Checked; nothing here is trusted. -/

namespace commonware_cryptography.handshake.sake.lawful
open Aeneas Aeneas.Std
open lawful.environment.model.symbolic lawful.laws.attacker lawful.environment.model.instance lawful.environment.model.trace lawful.environment.harness lawful.environment.extract
@[expose] public section

variable {H D : Type _} {HI : commonware_cryptography.lawful.environment.Hash H Term D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}
  {K : Type _} {KI : lawful.environment.rules.Exchange K Term Term Std.Usize} {k : K}

theorem listener_rejects_other_version_true (law : Lawful HI A h) (kl : KLawful KI k) (input : lawful.laws.inputs.Handshake) :
    lawful.laws.listener_rejects_other_version HI KI A h k input = RustM.ok true := by
  obtain ⟨ns, early, dialer, listener, dialerNow, dialerWindow, dialerSecret, listenerNow, listenerWindow, listenerSecret⟩ := input
  cases early <;>
    simp [lawful.laws.listener_rejects_other_version, lawful.environment.model.symbolic.start,
      lawful.environment.model.symbolic.identity, kdial_start_eq kl, klisten_start_eq law kl, kListenStart,
      listen_checks_eq, is_collision_eq law, hverifies, dialSignedK, listenOpening] <;>
    split_ifs <;> simp_all

theorem dialer_rejects_other_version_true (law : Lawful HI A h) (kl : KLawful KI k) (input : lawful.laws.inputs.DialerRejectsOtherVersion) :
    lawful.laws.dialer_rejects_other_version HI KI A h k input = RustM.ok true := by
  obtain ⟨⟨ns, early, dialer, listener, dialerNow, dialerWindow, dialerSecret, listenerNow, listenerWindow, listenerSecret⟩, msg⟩ := input
  cases early <;>
    simp [lawful.laws.dialer_rejects_other_version, lawful.environment.model.symbolic.start,
      lawful.environment.model.symbolic.identity, kdial_start_eq kl, klisten_start_eq law kl,
      kListenStart] <;>
    split_ifs <;>
    simp [kdial_end_eq law kl, kDialEnd, is_collision_eq law, hverifies, hDialSignedBack, dialKeptK,
      dialSignedK, listenSignedK, listenOpening] <;>
    split_ifs <;> (try split) <;> simp_all

end
end commonware_cryptography.handshake.sake.lawful
