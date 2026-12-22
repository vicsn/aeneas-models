module
public import CommonwareCryptography.ReedSolomon.Production.DecLocator

/-! # The model's decoders restore the originals of one lane

`high_core` and `low_core` put the theorems about the model's encoders and decoders together: when
the decoder's shards hold, at the received positions, the originals and the recovery elements that
the encoder computed, the decoder leaves the originals at the missing positions. Checked; nothing
here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.tables commonware_cryptography.reed_solomon.walsh
open commonware_cryptography.reed_solomon.skew
open commonware_cryptography.reed_solomon.field commonware_cryptography.reed_solomon.fwht
open commonware_cryptography.reed_solomon.novel commonware_cryptography.reed_solomon.algebra
open commonware_cryptography.reed_solomon.transform_claims
open commonware_cryptography.reed_solomon.low (np2 flag)
open commonware_cryptography.reed_solomon.locator_field (logZ)
open commonware_cryptography.reed_solomon.high_decode (Er Kn recv)
@[expose] public section
noncomputable section

/-- One lane as a work buffer of the model. -/
abbrev mk (d : alloc.vec.Vec Std.U16) (t : ExpLog) (sk : SkewT) : Work :=
  { elements := { data := d, exp := t.exp, log := t.log }, skew := sk }

theorem u16_eq_of_w {a b : Std.U16} (h : w a.val = w b.val) : a = b :=
  UScalar.eq_of_val_eq (w_inj _ _ (by scalar_tac) (by scalar_tac) h)

theorem size_np2 {O c n kk : Nat} (h : high_encode.Size O c n kk) : np2 (c + O) = 2 ^ kk := by
  obtain ⟨h1, h2, h3⟩ := h
  symm
  apply low.np2_eq _ _ (by omega)
  rcases kk with _ | m
  · exact Or.inl rfl
  · right
    rw [Nat.pow_succ] at h1
    simp only [Nat.add_sub_cancel]
    omega

theorem high_core (t : ExpLog) (sk : SkewT) (hT : TableSpec t.exp t.log) (hS : SkewSpec t.log sk)
    (O R : Std.Usize) (mu kk P : Nat) (hch : high_encode.Chunk O.val R.val (2 ^ mu) mu)
    (hsz : high_encode.Size O.val (2 ^ mu) (2 ^ kk) kk) (hkk : kk ≤ 16)
    (enc : alloc.vec.Vec Std.U16) (hP : enc.val.length = P * 2 ^ mu) (hP1 : O.val ≤ P * 2 ^ mu)
    (hP2 : P * 2 ^ mu < O.val + 2 ^ mu) (ew : Work)
    (hew : formal.environment.model.schedule.encode_high WInst (mk enc t sk) O R = .ok ew)
    (d : alloc.vec.Vec Std.U16) (fl : MFlags) (er : Slice Std.U16) (cr : Bool)
    (hd : d.val.length = 2 ^ kk)
    (hval : ∀ p ∈ Kn fl O.val R.val (2 ^ mu), d.val[p]! =
      if p < R.val then ew.elements.data.val[p]! else enc.val[p - 2 ^ mu]!)
    (hcnt : O.val ≤ (Kn fl O.val R.val (2 ^ mu)).card)
    (herl : er.val.length = 2 ^ kk)
    (her : ∀ i < 2 ^ kk, zf er i =
      ∑ j ∈ (Er fl O.val R.val (2 ^ mu)).erase i, logZ t.log (i ^^^ j)) (dw : Work)
    (hdw : formal.environment.model.schedule.decode_high WInst RInst (mk d t sk) O R er fl cr =
      .ok dw) :
    ∀ j < O.val, recv fl (2 ^ mu + j) = false →
      dw.elements.data.val[2 ^ mu + j]! = enc.val[j]! := by
  obtain ⟨kappa, hmk, hnk⟩ := hsz.chunks hch
  have hend := hsz.2.1
  have hch' := hch
  obtain ⟨hO, hR, -, hR1, hR2, hO2⟩ := hch'
  have h65 : 2 ^ kk ≤ 65536 := Nat.pow_le_pow_right (by decide) hkk
  obtain ⟨f, hf⟩ := high_codeword.codeword_exists (high_encode.wg (mk enc t sk)) (2 ^ mu) O.val
    (2 ^ kappa * 2 ^ mu) (by omega) (by omega)
  have h1 := high_encode.encode_high.spec (mk enc t sk) O R mu kappa P f ⟨hT, hS⟩ hmk hch hP hP1
    hP2 (by omega) hf
  rw [hew, WP.spec_ok] at h1
  have hcard : (Er fl O.val R.val (2 ^ mu)).card ≤ 2 ^ mu := by
    have := high_decode.card_Er fl O.val R.val (2 ^ mu)
    omega
  have h2 := high_decode.decode_high.spec (mk d t sk) O R er fl cr mu kk f ⟨hT, hS⟩ hkk hch hd
    hend herl her (by rw [hnk]; exact hf.1) hcard
    (by
      intro p hp
      show w (d.val[p]!).val = _
      rw [hval p hp]
      obtain ⟨hp1, hp2, hp3⟩ := (high_decode.mem_Kn _ _ _ _ _).mp hp
      by_cases hpR : p < R.val
      · rw [ite_eq_left hpR]
        exact h1.2 p hpR
      · rw [ite_eq_right hpR]
        have h := hf.2.1 (p - 2 ^ mu) (by omega)
        rw [show 2 ^ mu + (p - 2 ^ mu) = p by omega] at h
        rw [h]
        rfl)
    (fun x h1 h2 => hf.2.2 x h1 (by omega))
  rw [hdw, WP.spec_ok] at h2
  intro j hj hr
  apply u16_eq_of_w
  have h3 := h2.2 (2 ^ mu + j) ((high_decode.mem_Er _ _ _ _ _).mpr ⟨by omega, Or.inl hr⟩)
    (Or.inl (by omega))
  exact h3.trans (hf.2.1 j hj)

theorem low_core (t : ExpLog) (sk : SkewT) (hT : TableSpec t.exp t.log) (hS : SkewSpec t.log sk)
    (O R : Std.Usize) (kk Q : Nat) (hR : 1 ≤ R.val) (hsup : np2 O.val + R.val ≤ 65536)
    (hend : np2 O.val + R.val ≤ 2 ^ kk) (hkk : kk ≤ 16)
    (enc : alloc.vec.Vec Std.U16) (hQ : enc.val.length = Q * np2 O.val)
    (hQ1 : R.val ≤ Q * np2 O.val) (hQ2 : Q * np2 O.val < R.val + np2 O.val) (ew : Work)
    (hew : formal.environment.model.schedule.encode_low WInst (mk enc t sk) O R = .ok ew)
    (d : alloc.vec.Vec Std.U16) (fl : MFlags) (er : Slice Std.U16) (cr : Bool)
    (hd : d.val.length = 2 ^ kk)
    (hval : ∀ p ∈ low_decode.receivedSet fl O.val (np2 O.val) (np2 O.val + R.val), d.val[p]! =
      if p < O.val then enc.val[p]! else ew.elements.data.val[p - np2 O.val]!)
    (hcnt : O.val ≤ (low_decode.receivedSet fl O.val (np2 O.val) (np2 O.val + R.val)).card)
    (herl : np2 O.val + R.val ≤ er.val.length)
    (her : ∀ i < np2 O.val + R.val, locator_field.gx (sget er i) = locator_field.locProd
      (low.erasedLow fl O.val (np2 O.val) (np2 O.val + R.val) (2 ^ kk)) i) (dw : Work)
    (hdw : formal.environment.model.schedule.decode_low WInst RInst (mk d t sk) O R er fl cr =
      .ok dw) :
    ∀ j < O.val, flag fl j = false → dw.elements.data.val[j]! = enc.val[j]! := by
  have hle := low.le_np2 O.val
  have h1 := low_encode.encode_low.spec (mk enc t sk) O R Q ⟨hT, hS⟩ hR hsup hQ1 hQ2
    (by show Q * np2 O.val ≤ enc.val.length; omega)
  rw [hew, WP.spec_ok] at h1
  obtain ⟨hs1, a, ha, hva⟩ := h1
  have h2 := low_decode.decode_low.spec (mk d t sk) O R er fl cr kk a ⟨hT, hS⟩ hkk hd hsup hend herl
    her hcnt
    (by
      intro p hp
      show w (d.val[p]!).val = _
      rw [hval p hp]
      obtain ⟨hp1, hp2, hp3⟩ := (low_decode.mem_receivedSet _ _ _ _ _).mp hp
      by_cases hpO : p < O.val
      · rw [ite_eq_left hpO, ha p (by omega), ite_eq_left hpO]
        rfl
      · rw [ite_eq_right hpO]
        have h := hva (p - np2 O.val) (by omega)
        rw [show np2 O.val + (p - np2 O.val) = p by omega] at h
        exact h)
    (by
      intro x h1 h2
      rw [ha x h2, ite_eq_right (by omega)])
  rw [hdw, WP.spec_ok] at h2
  intro j hj hr
  apply u16_eq_of_w
  have h3 := h2.2.1 j hj hr
  refine h3.trans ?_
  rw [ha j (by omega), ite_eq_left hj]
  rfl

end
end
end commonware_cryptography.reed_solomon.production
