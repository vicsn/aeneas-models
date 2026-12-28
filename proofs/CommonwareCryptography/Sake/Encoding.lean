module
public import CommonwareCryptography.Sake.Sanity

/-! # Keys of small order and substituted keys

Proves `steps_reject_low_order` and `listener_rejects_reencoded_key` of
`cryptography/src/handshake/sake/lawful/laws.rs`. Checked; nothing here is trusted. -/

namespace commonware_cryptography.handshake.sake.lawful
open Aeneas Aeneas.Std
open lawful.environment.model.symbolic lawful.laws.attacker lawful.environment.model.instance lawful.environment.model.trace lawful.environment.harness lawful.environment.extract
@[expose] public section

variable {H D : Type _} {HI : commonware_cryptography.lawful.environment.Hash H Term D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}
  {K : Type _} {KI : lawful.environment.rules.Exchange K Term Term Std.Usize} {k : K}

theorem low_order_eq (t : Term) : lawful.laws.terms.low_order t = RustM.ok (lowOrder t) := by
  cases t <;> simp [lawful.laws.terms.low_order, lowOrder]

theorem steps_reject_low_order_true (law : Lawful HI A h) (input : (lawful.laws.inputs.StepsRejectLowOrder D)) :
    lawful.laws.steps_reject_low_order HI A h input = RustM.ok true := by
  obtain ⟨⟨early, transcript, now, window, signer, fresh⟩, peer, syn, secret, kept, synAck⟩ := input
  simp only [lawful.laws.steps_reject_low_order, clone_ok, bind_ok,
    hlisten_start_eq law, hdial_end_eq law, hListenStart, hDialEnd, low_order_eq, accepts]
  split_ifs <;> simp_all

theorem listener_rejects_reencoded_key_true (law : Lawful HI A h) (kl : KLawful KI k)
    (input : lawful.laws.inputs.ListenerRejectsReencodedKey) :
    lawful.laws.listener_rejects_reencoded_key HI KI A h k input = RustM.ok true := by
  obtain ⟨⟨ns, early, dialer, listener, dialerNow, dialerWindow, dialerSecret, listenerNow, listenerWindow, listenerSecret⟩, epk⟩ := input
  by_cases he : epk = pubF kl dialerSecret
  · subst he
    simp [lawful.laws.listener_rejects_reencoded_key, lawful.environment.model.symbolic.start,
      lawful.environment.model.symbolic.identity, kdial_start_eq kl]
  · have he' : pubF kl dialerSecret ≠ epk := Ne.symm he
    cases early <;>
      simp [lawful.laws.listener_rejects_reencoded_key, lawful.environment.model.symbolic.start,
        lawful.environment.model.symbolic.identity, kdial_start_eq kl, he, listen_checks_eq,
        klisten_start_eq law kl, kListenStart, is_collision_eq law, hverifies, dialSignedK,
        listenOpening] <;>
      split_ifs <;> (try split) <;> simp_all

end
end commonware_cryptography.handshake.sake.lawful
