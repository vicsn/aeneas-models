module
public import CommonwareCryptography.ReedSolomon.Production.DecLoops

/-! # One decode of the shards

`chain_ok`: the steps of a decode, from the scaling of the received shards to the reveal of the
missing ones, return, and on every lane they are the model's `decode_domain` and
`reveal_missing`. Both decoders run these steps with their own ranges. Checked; nothing here is
trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck
@[expose] public section
noncomputable section

abbrev mDomain := @lawful.environment.model.schedule.decode_domain Work MFlags WInst RInst

theorem shard_count_work (t : ExpLog) (sk : SkewT) (v : View) (k : Nat) :
    WInst.shard_count (work t sk v k) = .ok v.shard_count := by
  obtain ⟨n, e, h⟩ := exists_of_spec (low.shard_count.spec (work t sk v k))
  have e' : WInst.shard_count (work t sk v k) = .ok n := e
  rw [e']
  have : n = v.shard_count := UScalar.eq_of_val_eq (by rw [h]; exact lane_length v k)
  rw [this]

/-- The steps of a decode, with the views they return and what they give back. -/
structure Chain (e : Eng) (t : ExpLog) (fl : Bits) (er : Slice Std.U16)
    (F0 F1 : URange → (View → Data) → View →
      RustM (Std.Usize × Std.Usize × Data × (Data → Data)))
    (F2 : URange → (View → Data) → View →
      RustM (Std.Usize × Std.Usize × Data × (Data → Data)))
    (F3 : URange → (View → Data) → View → RustM (Data × (Data → Data)))
    (v : View) (fc c en : Std.Usize) (it2 it3 : URange)
    (v1 v2 v3 v4 v5 v6 v7 v8 v9 : View) (b1 b3 b8 b9 : Data → Data)
    (z2 z4 i5 d6 f7 : View → View) : Prop where
  e1 : F0 { start := 0#usize, «end» := fc } (fun srm => srm.data) v = .ok (ret4 v1 b1)
  h1 : ∀ s, b1 s = s
  e2 : engine.shards.ShardsRefMut.zero RangeInst v1 { start := fc, «end» := c } = .ok (v2, z2)
  h2 : Back v1 z2
  e3 : F1 { start := c, «end» := en } (fun srm => srm.data) v2 = .ok (ret4 v3 b3)
  h3 : ∀ s, b3 s = s
  e4 : engine.shards.ShardsRefMut.zero RangeFromInst v3 { start := en } = .ok (v4, z4)
  h4 : Back v3 z4
  e5 : SInst.ifft e v4 0#usize v.shard_count en 0#usize = .ok (v5, i5)
  h5 : Back v4 i5
  e6 : engine.utils.formal_derivative v5 = .ok (v6, d6)
  h6 : Back v5 d6
  e7 : SInst.fft e v6 0#usize v.shard_count en 0#usize = .ok (v7, f7)
  h7 : Back v6 f7
  e8 : F2 it2 (fun srm => srm.data) v7 = .ok (ret4 v8 b8)
  h8 : ∀ s, b8 s = s
  e9 : F3 it3 (fun srm => srm.data) v8 = .ok (ret2 v9 b9)
  h9 : ∀ s, b9 s = s
  u8 : Upd v v8
  u9 : Upd v v9
  m7 : ∀ k < lanes v, mDomain (work t e.skew v k) er (flagsOf fl) fc c en = .ok (work t e.skew v7 k)
  m8 : ∀ k < lanes v, mReveal (work t e.skew v7 k) er (flagsOf fl) it2.end it2.start =
    .ok (work t e.skew v8 k)
  m9 : ∀ k < lanes v, mReveal (work t e.skew v8 k) er (flagsOf fl) it3.end it3.start =
    .ok (work t e.skew v9 k)

theorem chain_ok (e : Eng) (t : ExpLog) (he : EngineOk e t) (fl : Bits) (er : Slice Std.U16)
    {F0 F1 F2 F3} (H0 : ScaleLoop t e.skew fl er F0) (H1 : ScaleLoop t e.skew fl er F1)
    (H2 : RevealLoop t e.skew fl er ret4 F2) (H3 : RevealLoop t e.skew fl er ret2 F3)
    (v : View) (fc c en : Std.Usize) (it2 it3 : URange) (j : Nat) (hv : WF v) (hj : j ≤ 16)
    (hn : v.shard_count.val = 2 ^ j) (q1 : fc.val ≤ c.val) (q2 : c.val ≤ en.val)
    (q3 : en.val ≤ 2 ^ j) (q4 : en.val ≤ er.val.length) (q5 : it2.end.val ≤ en.val)
    (q6 : it3.end.val ≤ en.val) :
    ∃ v1 v2 v3 v4 v5 v6 v7 v8 v9 b1 b3 b8 b9 z2 z4 i5 d6 f7,
      Chain e t fl er F0 F1 F2 F3 v fc c en it2 it3 v1 v2 v3 v4 v5 v6 v7 v8 v9 b1 b3 b8 b9
        z2 z4 i5 d6 f7 := by
  have h65 : v.shard_count.val ≤ 65536 := by
    rw [hn]; exact Nat.pow_le_pow_right (by decide) hj
  have h0 : (0#usize : Std.Usize).val = 0 := rfl
  obtain ⟨v1, b1, e1, u1, h1, r1⟩ := H0 v { start := 0#usize, «end» := fc } (fun srm => srm.data)
    hv (by dsimp only; omega) (by dsimp only; omega)
  have w1 := u1.wf hv
  obtain ⟨⟨v2, z2⟩, e2, u2, h2, r2⟩ := exists_of_spec (zero_range.lanes t e.skew v1 fc c w1 q1
    (by rw [u1.1]; omega))
  have w2 := u2.wf w1
  have u12 := u1.trans u2
  obtain ⟨v3, b3, e3, u3, h3, r3⟩ := H1 v2 { start := c, «end» := en } (fun srm => srm.data)
    w2 (by rw [u12.1]; dsimp only; omega) (by dsimp only; omega)
  have w3 := u3.wf w2
  have u13 := u12.trans u3
  obtain ⟨⟨v4, z4⟩, e4, u4, h4, r4⟩ := exists_of_spec (zero_from.lanes t e.skew v3 en w3
    (by rw [u13.1]; omega))
  have w4 := u4.wf w3
  have u14 := u13.trans u4
  obtain ⟨⟨v5, i5⟩, e5, u5, h5, r5⟩ := exists_of_spec (ifft.lanes e t he v4 0#usize v.shard_count en
    0#usize j w4 hj hn (by omega) (by rw [u14.1]; omega) (Or.inr (by omega)))
  have w5 := u5.wf w4
  have u15 := u14.trans u5
  obtain ⟨⟨v6, d6⟩, e6, u6, h6, r6⟩ := exists_of_spec (formal_derivative.lanes t e.skew v5 w5)
  have w6 := u6.wf w5
  have u16 := u15.trans u6
  obtain ⟨⟨v7, f7⟩, e7, u7, h7, r7⟩ := exists_of_spec (fft.lanes e t he v6 0#usize v.shard_count en
    0#usize j w6 hj hn (by omega) (by rw [u16.1]; omega) (Or.inr (by omega)))
  have w7 := u7.wf w6
  have u17 := u16.trans u7
  obtain ⟨v8, b8, e8, u8, h8, r8⟩ := H2 v7 it2 (fun srm => srm.data) w7
    (by rw [u17.1]; omega) (by omega)
  have w8 := u8.wf w7
  have u18 := u17.trans u8
  obtain ⟨v9, b9, e9, u9, h9, r9⟩ := H3 v8 it3 (fun srm => srm.data) w8
    (by rw [u18.1]; omega) (by omega)
  refine ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, b1, b3, b8, b9, z2, z4, i5, d6, f7,
    ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, e8, h8, e9, h9, u18, u18.trans u9,
      fun k hk => ?_, fun k hk => r8 k (by rw [u17.lanes]; exact hk),
      fun k hk => r9 k (by rw [u18.lanes]; exact hk)⟩⟩
  unfold mDomain lawful.environment.model.schedule.decode_domain
  refine bind_eq (shard_count_work t e.skew v k) ?_
  refine bind_eq (r1 k hk) ?_
  refine bind_eq (r2 k (by rw [u1.lanes]; exact hk)) ?_
  refine bind_eq (r3 k (by rw [u12.lanes]; exact hk)) ?_
  have r4' := r4 k (by rw [u13.lanes]; exact hk)
  rw [u13.1] at r4'
  refine bind_eq r4' ?_
  refine bind_eq (r5 k (by rw [u14.lanes]; exact hk)) ?_
  refine bind_eq (r6 k (by rw [u15.lanes]; exact hk)) ?_
  exact r7 k (by rw [u16.lanes]; exact hk)

end
end
end commonware_cryptography.reed_solomon.production
