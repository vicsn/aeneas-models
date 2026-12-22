module
public import CommonwareCryptography.ReedSolomon.Production.EncWork
public import CommonwareCryptography.ReedSolomon.Production.EngineNew

/-! # The high-rate encoder

`HighRateEncoder` with the `Scalar` engine runs the model's schedule `encode_high` on every element of
its shards: proves `high_rate_encoder_matches_schedule` of
`cryptography/src/reed_solomon/formal/claims.rs`. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production.enc_high
open Aeneas Aeneas.Std LawfulCheck
@[expose] public section
noncomputable section

abbrev Enc := rate.rate_high.HighRateEncoder Eng

/-! ## A new encoder -/

theorem supports_ok (O R c n : Std.Usize) (mu : Nat) (h : Cfg R O c n mu) :
    rate.rate_high.HighRate.supports SInst O R = .ok true := by
  have h1 := h.posA
  have h2 := h.posM
  have h3 := h.ltA
  have h4 := h.ltM
  have h5 := h.sum
  obtain ⟨s, e, hs⟩ := add_ok c O (by scalar_tac)
  unfold rate.rate_high.HighRate.supports
  simp only [engine.GF_ORDER]
  rw [ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac),
    ite_eq_left (by scalar_tac), next_pow_ok R c mu h.chunk]
  simp only [Std.bind_ok, e]
  congr 1
  apply decide_eq_true
  scalar_tac

theorem work_count_ok (O R c n : Std.Usize) (mu : Nat) (h : Cfg R O c n mu) :
    rate.rate_high.HighRateEncoder.work_count SInst O R = .ok n := by
  unfold rate.rate_high.HighRateEncoder.work_count rate.rate_high.HighRateEncoder.supports
  simp only [supports_ok O R c n mu h, massert_ok True trivial, Std.bind_ok,
    next_pow_ok R c mu h.chunk]
  exact next_mult_ok O c n h.chunk.pos h.mult

/-- `HighRateEncoder::new` without a work buffer. -/
theorem new_ok (e : Eng) (O R B c n w : Std.Usize) (mu : Nat) (os : Nat → List Std.U8)
    (h : Cfg R O c n mu) (hf : Fits n.val B.val w.val) :
    ∃ x : EWork, rate.rate_high.HighRateEncoder.new SInst O R B e none =
        .ok (core.result.Result.Ok { engine := e, work := x }) ∧ WorkOk x O R B n w ∧
      x.original_received_count = 0#usize ∧ Held x os B.val n.val w.val 0 := by
  obtain ⟨x0, x, e0, e1, h1, h2, h3⟩ := reset_new_work_ok O R B n w os hf
  refine ⟨x, ?_, h1, h2, h3⟩
  have hB : ¬ B = 0#usize := by
    have := hf.pos
    scalar_tac
  unfold rate.rate_high.HighRateEncoder.new core.option.Option.unwrap_or_default
  simp only [rate.encoder_work.EncoderWork.Insts.CoreDefaultDefault.default, e0, Std.bind_ok]
  unfold rate.rate_high.HighRateEncoder.reset_work rate.rate_high.HighRateEncoder.validate
    rate.rate_high.HighRate.validate
  simp only [supports_ok O R c n mu h, work_count_ok O R c n mu h, Std.bind_ok, hB, ite_false,
    ite_true, lift, and_one_zero B hf.even, bne_self_eq_false, Bool.false_eq_true,
    core.result.Result.Insts.CoreOpsTry.branch, validate_work_size_ok n B w h.n_pos hf, e1,
    uncurry_apply_pair]

/-! ## Adding the originals -/

theorem add_loop_false (m : Nat) (e : Enc) (s : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize)
    (hm : m = s.val.length - i.val) :
    formal.environment.codec.add_originals_high_loop e s false i =
      .ok (e.engine.mul16, e.engine.skew, e.work, false) := by
  have := s.property
  induction m generalizing i with
  | zero =>
    unfold formal.environment.codec.add_originals_high_loop
    dsimp only
    rw [ite_eq_right (by scalar_tac)]
  | succ m ih =>
    unfold formal.environment.codec.add_originals_high_loop
    dsimp only
    obtain ⟨i', e3, hi'⟩ := add_ok i 1#usize (by scalar_tac)
    have hi1 : i'.val = i.val + 1 := hi'
    rw [ite_eq_left (by scalar_tac)]
    simp only [Bool.false_eq_true, ite_false, Std.bind_ok, uncurry_apply_pair, e3]
    exact ih i' (by omega)

theorem add_loop_ok (m : Nat) (e : Enc) (s : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize)
    (O R B n w : Std.Usize) (hm : m = s.val.length - i.val) (hi : i.val ≤ s.val.length)
    (hOs : O.val = s.val.length) (hO : O.val ≤ n.val) (hw : WorkOk e.work O R B n w)
    (hf : Fits n.val B.val w.val) (hr : e.work.original_received_count = i)
    (hh : Held e.work (origs s) B.val n.val w.val i.val)
    (hd : ∀ j < i.val, (origs s j).length = B.val) :
    ∃ x b, formal.environment.codec.add_originals_high_loop e s true i =
        .ok (e.engine.mul16, e.engine.skew, x, b) ∧
      (b = true → WorkOk x O R B n w ∧ x.original_received_count = O ∧
        Held x (origs s) B.val n.val w.val s.val.length ∧
        ∀ j < s.val.length, (origs s j).length = B.val) ∧
      (b = false → ∃ j < s.val.length, (origs s j).length ≠ B.val) := by
  have := s.property
  induction m generalizing i e with
  | zero =>
    unfold formal.environment.codec.add_originals_high_loop
    dsimp only
    rw [ite_eq_right (by scalar_tac)]
    have hie : i.val = s.val.length := by omega
    refine ⟨e.work, true, rfl, fun _ => ⟨hw, ?_, by rw [← hie]; exact hh, by rw [← hie]; exact hd⟩,
      fun h => by simp at h⟩
    rw [hr]
    exact UScalar.eq_of_val_eq (by omega)
  | succ m ih =>
    obtain ⟨i', e3, hi'⟩ := add_ok i 1#usize (by scalar_tac)
    have hi1 : i'.val = i.val + 1 := hi'
    have hv : (alloc.vec.Vec.deref s.val[i.val]!).val = origs s i.val := by
      unfold origs alloc.vec.Vec.deref
      rw [Slice.from_val]
    unfold formal.environment.codec.add_originals_high_loop
    dsimp only
    rw [ite_eq_left (by scalar_tac), slice_index_ok s i (by omega)]
    simp only [ite_true, Std.bind_ok, alloc.vec.Vec.as_slice,
      rate.rate_high.HighRateEncoder.add_original_shard]
    by_cases hl : (origs s i.val).length = B.val
    · obtain ⟨x', e1, w1, r1, h1⟩ := add_shard_ok e.work O R B n w (origs s)
        (alloc.vec.Vec.deref s.val[i.val]!) hw hf (by rw [hr]; omega) hO (by rw [hr]; exact hh)
        (by rw [hr]; exact hv) (by rw [hv]; exact hl)
      rw [e1]
      simp only [Std.bind_ok, uncurry_apply_pair, core.result.Result.is_ok, e3]
      rw [hr] at r1 h1
      apply ih { engine := e.engine, work := x' } i' (by omega) (by omega) w1
        (UScalar.eq_of_val_eq (by rw [hi1]; exact r1)) (by rw [hi1]; exact h1)
      intro j hj
      by_cases hj' : j = i.val
      · rw [hj', hl]
      · exact hd j (by omega)
    · obtain ⟨er, e1⟩ := add_shard_err e.work (alloc.vec.Vec.deref s.val[i.val]!)
        (by rw [hr, hw.original]; omega) (by rw [hv, hw.bytes]; exact hl)
      rw [e1]
      simp only [Std.bind_ok, uncurry_apply_pair, core.result.Result.is_ok, e3]
      rw [add_loop_false m _ s i' (by omega)]
      exact ⟨e.work, false, rfl, fun h => by simp at h, fun _ => ⟨i.val, by omega, hl⟩⟩

/-! ## Encoding -/

theorem min_ok (x y : Std.Usize) : ∃ z : Std.Usize, core.cmp.min core.cmp.OrdUsize x y = .ok z ∧
    (if x < y then .ok x else .ok y : RustM Std.Usize) = .ok z ∧ z.val ≤ x.val ∧ z.val ≤ y.val ∧
    (x.val < y.val → z = x) := by
  by_cases h : x < y
  · have h' : x.val < y.val := h
    refine ⟨x, ?_, by rw [ite_eq_left h], Nat.le_refl _, by omega, fun _ => rfl⟩
    simp [core.cmp.min]
    scalar_tac
  · have h' : y.val ≤ x.val := by scalar_tac
    refine ⟨y, ?_, by rw [ite_eq_right h], h', Nat.le_refl _, fun h => by omega⟩
    simp [core.cmp.min]
    scalar_tac

/-- The loop over the full chunks. -/
theorem encode_loop_ok (e : Eng) (t : ExpLog) (he : EngineOk e t) (v : View)
    (back : Slice Chunk → Slice Chunk) (O c cs : Std.Usize) (mu q : Nat) (hv : WF v)
    (hc : c.val = 2 ^ mu) (hmu : mu ≤ 16) (hq : cs.val = q * c.val) (h1 : c.val ≤ cs.val)
    (h2 : c.val + O.val ≤ 65536) (h3 : O.val ≤ v.shard_count.val) (h4 : cs.val ≤ O.val) :
    ∃ (v' : View) (cs' : Std.Usize) (back' : Slice Chunk → Slice Chunk) (q' : Nat),
      rate.rate_high.HighRateEncoder.encode_loop SInst back e v.shard_count v.shard_chunk_count v.data
        O c cs = .ok (v'.shard_count, v'.shard_chunk_count, v'.data, cs', back') ∧
      Upd v v' ∧ (∀ s, back' s = back s) ∧ cs'.val = q' * c.val ∧ c.val ≤ cs'.val ∧
      cs'.val ≤ O.val ∧ O.val < cs'.val + c.val ∧
      ∀ k < lanes v, formal.environment.model.schedule.encode_high_full_chunks_loop WInst
        (work t e.skew v k) O c cs = .ok (cs', work t e.skew v' k) := by
  have hpos : 0 < c.val := by rw [hc]; exact Nat.two_pow_pos mu
  obtain ⟨d, e1, hd⟩ := add_ok cs c (by scalar_tac)
  by_cases hle : d.val ≤ O.val
  · obtain ⟨⟨v1, b1⟩, e2, u1, k1, m1⟩ := exists_of_spec
      (ifft_skew_end.lanes e t he v cs c c mu hv hmu hc (Nat.le_refl _) (by omega) (by omega))
    have hz : (0#usize : Std.Usize).val = 0 := rfl
    obtain ⟨⟨v2, b2⟩, e3, u2, k2, m2⟩ := exists_of_spec
      (xor_within.lanes t e.skew v1 0#usize cs c (u1.wf hv) (by rw [u1.1]; omega)
        (by rw [u1.1]; omega) (by omega))
    have u := u1.trans u2
    obtain ⟨v', cs', back', q', e4, u', hb, g1, g2, g3, g4, m'⟩ := encode_loop_ok e t he v2
      (fun s1 => back (b1 { v1 with data := (b2 { v2 with data := s1 }).data }).data) O c d mu
      (q + 1) (u.wf hv) hc hmu (by rw [hd, hq, Nat.add_mul, Nat.one_mul]) (by omega) h2
      (by rw [u.1]; exact h3) hle
    refine ⟨v', cs', back', q', ?_, u.trans u', fun s => ?_, g1, g2, g3, g4, fun k hk => ?_⟩
    · unfold rate.rate_high.HighRateEncoder.encode_loop
      simp only [e1, Std.bind_ok]
      rw [ite_eq_left (by exact hle)]
      have e2' : engine.utils.ifft_skew_end SInst e
        (⟨v.shard_count, v.shard_chunk_count, v.data⟩ : View) cs c c = _ := e2
      rw [e2']
      simp only [Std.bind_ok, uncurry_apply_pair]
      rw [e3]
      simp only [Std.bind_ok, uncurry_apply_pair]
      exact e4
    · rw [hb, k1, k2]
    · unfold formal.environment.model.schedule.encode_high_full_chunks_loop
      have a1 := m1 k hk
      have a2 := m2 k (by rw [u1.lanes]; exact hk)
      have a3 := m' k (by rw [u.lanes]; exact hk)
      simp only [e1, Std.bind_ok] at a1 a2 ⊢
      rw [ite_eq_left (by exact hle), a1]
      simp only [Std.bind_ok]
      rw [a2]
      simp only [Std.bind_ok]
      exact a3
  · refine ⟨v, cs, back, q, ?_, Upd.refl v, fun _ => rfl, hq, h1, h4, by omega, fun k hk => ?_⟩
    · unfold rate.rate_high.HighRateEncoder.encode_loop
      simp only [e1, Std.bind_ok]
      rw [ite_eq_right (by exact hle)]
    · unfold formal.environment.model.schedule.encode_high_full_chunks_loop
      simp only [e1, Std.bind_ok]
      rw [ite_eq_right (by exact hle)]
termination_by O.val - cs.val
decreasing_by omega

/-- `HighRateEncoder::encode` runs the model's schedule on every lane. -/
theorem encode_ok (e : Eng) (t : ExpLog) (he : EngineOk e t) (x : EWork) (O R B c n w : Std.Usize)
    (mu : Nat) (h : Cfg R O c n mu) (hw : WorkOk x O R B n w) (hf : Fits n.val B.val w.val)
    (hr : x.original_received_count = O) :
    ∃ (x' : EWork) (back : core.result.Result encoder_result.EncoderResult Error → Enc),
      rate.rate_high.HighRateEncoder.encode SInst { engine := e, work := x } =
        .ok (core.result.Result.Ok { work := x' }, back) ∧ WorkOk x' O R B n w ∧
      ∀ k < B.val / 2, ∃ m, formal.environment.model.schedule.encode_high WInst
          (work t e.skew (sview x.shards) k) O R = .ok m ∧
        m.elements.data.val.length = n.val ∧ ∀ i < R.val, m.elements.data.val[i]! =
          byteElem (shardBytes (sview x'.shards) i B.val) k := by
  have hcn := h.c_le
  have hpos := h.chunk.pos
  obtain ⟨hc, hRc, _, hmu⟩ := h.chunk
  have hsum := h.sum
  have hOn := h.le
  obtain ⟨P, hP⟩ := h.whole
  have hz : (0#usize : Std.Usize).val = 0 := rfl
  -- It is enough to follow the lanes.
  have fin : ∀ v5 : View, Upd (sview x.shards) v5 → (∀ k < lanes (sview x.shards),
      formal.environment.model.schedule.encode_high WInst (work t e.skew (sview x.shards) k) O R =
        .ok (work t e.skew v5 k)) →
      ∃ x' : EWork, rate.encoder_work.EncoderWork.undo_last_chunk_encoding
        { x with shards := { x.shards with data := { slice := v5.data } } } = .ok x' ∧
      WorkOk x' O R B n w ∧
      ∀ k < B.val / 2, ∃ m, formal.environment.model.schedule.encode_high WInst
          (work t e.skew (sview x.shards) k) O R = .ok m ∧
        m.elements.data.val.length = n.val ∧ ∀ i < R.val, m.elements.data.val[i]! =
          byteElem (shardBytes (sview x'.shards) i B.val) k := by
    intro v5 hu hm
    obtain ⟨x', e1, w1, g⟩ := undo_work_ok x O R B n w hw hf h.A_le v5 hu
    refine ⟨x', e1, w1, fun k hk => ⟨_, hm k ?_, ?_, fun i hi => ?_⟩⟩
    · show k < 32 * x.shards.shard_chunk_count.val
      rw [hw.chunks]
      have := hf.le
      omega
    · show (lane v5 k).val.length = _
      rw [lane_length, hu.1]
      exact congrArg _ hw.count
    · rw [g i hi k hk]
      apply lane_get
      rw [hu.1]
      show i < x.shards.shard_count.val
      rw [hw.count]
      omega
  obtain ⟨bk, e0, hbk⟩ := encode_begin_ok x O R B n w hw (hr.trans hw.original.symm)
  have hn : (sview x.shards).shard_count = n := hw.count
  have hv := hw.wf
  generalize sview x.shards = v at *
  obtain ⟨fc, em, em', hf1, hf2, hf3⟩ := min_ok O c
  obtain ⟨⟨v1, b1⟩, e1, u1, k1, m1⟩ := exists_of_spec
    (zero_range.lanes t e.skew v fc c hv hf2 (by rw [hn]; exact hcn))
  obtain ⟨⟨v2, b2⟩, e2, u2, k2, m2⟩ := exists_of_spec
    (ifft_skew_end.lanes e t he v1 0#usize c fc mu (u1.wf hv) hmu hc hf2 (by rw [u1.1, hn]; omega)
      (by
        rcases Nat.eq_zero_or_pos mu with h0 | h0
        · left; rw [hc, h0]; rfl
        · right
          have := h.points 0 (by have := h.posM; omega)
          omega))
  have u12 := u1.trans u2
  have hz0 : (0#usize + c : RustM Std.Usize) = .ok c := by
    obtain ⟨z, ez, hzv⟩ := add_ok 0#usize c (by scalar_tac)
    rw [ez, UScalar.eq_of_val_eq (show z.val = c.val by omega)]
  unfold rate.rate_high.HighRateEncoder.encode
  simp only [e0, Std.bind_ok, uncurry_apply_pair, next_pow_ok R c mu h.chunk, em, e1, e2]
  by_cases hbig : c.val < O.val
  · rw [ite_eq_left (by exact hbig)]
    obtain ⟨v3, cs, b3, q, e3, u3, k3, g1, g2, g3, g4, m3⟩ := encode_loop_ok e t he v2 (fun s1 => s1)
      O c c mu 1 (u12.wf hv) hc hmu (by omega) (Nat.le_refl _) hsum (by rw [u12.1, hn]; exact hOn)
      (by omega)
    have u13 := u12.trans u3
    obtain ⟨l, e4, hl⟩ := rem_ok O c (by omega)
    have hl' : cs.val + l.val = O.val := by
      have : O.val = (O.val - cs.val) + q * c.val := by omega
      rw [hl, this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [e3, e4, Std.bind_ok, uncurry_apply_pair]
    by_cases hl0 : 0 < l.val
    · rw [ite_eq_left (by exact hl0)]
      obtain ⟨z, e5, hzv⟩ := add_ok cs l (by scalar_tac)
      have hpts := h.points q (by omega)
      have hend := chunk_end q c.val O.val P (by omega) (by omega)
      obtain ⟨⟨v4, b4⟩, e6, u4, k4, m4⟩ := exists_of_spec
        (zero_from.lanes t e.skew v3 z (u13.wf hv) (by rw [u13.1, hn]; omega))
      have u14 := u13.trans u4
      obtain ⟨⟨v5, b5⟩, e7, u5, k5, m5⟩ := exists_of_spec
        (ifft_skew_end.lanes e t he v4 cs c l mu (u14.wf hv) hmu hc (by omega)
          (by rw [u14.1, hn]; omega) (by omega))
      have u15 := u14.trans u5
      obtain ⟨⟨v6, b6⟩, e8, u6, k6, m6⟩ := exists_of_spec
        (xor_within.lanes t e.skew v5 0#usize cs c (u15.wf hv) (by rw [u15.1, hn]; omega)
          (by rw [u15.1, hn]; omega) (by omega))
      have u16 := u15.trans u6
      obtain ⟨⟨v7, b7⟩, e9, u7, k7, m7⟩ := exists_of_spec
        (fft.lanes e t he v6 0#usize c R 0#usize mu (u16.wf hv) hmu hc hRc
          (by rw [u16.1, hn]; omega) (by omega))
      have u17 := u16.trans u7
      obtain ⟨x', f1, f2, f3⟩ := fin v7 u17 (by
        intro k hk
        obtain ⟨d, e10, hd⟩ := add_ok cs c (by scalar_tac)
        have a1 := m1 k hk
        have a2 := m2 k (by rw [u1.lanes]; exact hk)
        have a3 := m3 k (by rw [u12.lanes]; exact hk)
        have a4 := m4 k (by rw [u13.lanes]; exact hk)
        have a5 := m5 k (by rw [u14.lanes]; exact hk)
        have a6 := m6 k (by rw [u15.lanes]; exact hk)
        have a7 := m7 k (by rw [u16.lanes]; exact hk)
        have a8 : WInst.shard_count (work t e.skew v3 k) = .ok v3.shard_count := by
          show formal.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelScheduleWork.shard_count
            (work t e.skew v3 k) = _
          unfold formal.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelScheduleWork.shard_count
          congr 1
          apply UScalar.eq_of_val_eq
          have := lane_length v3 k
          simpa [work, els] using this
        simp only [hz0, e10, Std.bind_ok] at a1 a2 a3 a4 a5 a6 a7 a8
        unfold formal.environment.model.schedule.encode_high
          formal.environment.model.schedule.encode_high_full_chunks
        simp only [model_pow_ok R c mu h.chunk, em', Std.bind_ok, a1, a2]
        rw [ite_eq_left (by exact hbig)]
        simp only [a3, e4, Std.bind_ok, uncurry_apply_pair]
        rw [ite_eq_left (by exact hl0)]
        simp only [e5, e10, a8, a4, a5, a6, a7, Std.bind_ok])
      have e6' : engine.shards.ShardsRefMut.zero RangeFromInst
        (⟨v3.shard_count, v3.shard_chunk_count, v3.data⟩ : View) { start := z } = _ := e6
      have e9' : engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.fft
        e (⟨v6.shard_count, v6.shard_chunk_count, v6.data⟩ : View) 0#usize c R 0#usize = _ := e9
      simp only [e5, e6', e7, e8, Std.bind_ok, uncurry_apply_pair]
      rw [e9']
      simp only [Std.bind_ok, uncurry_apply_pair, k1 _, k2 _, k3, k4 _, k5 _, k6 _, k7 _]
      have hbk' := hbk v7 u17
      rw [hbk', f1]
      simp only [Std.bind_ok, encoder_result.EncoderResult.new, uncurry_apply_pair]
      exact ⟨x', _, rfl, f2, f3⟩
    · rw [ite_eq_right (by exact hl0)]
      obtain ⟨⟨v7, b7⟩, e9, u7, k7, m7⟩ := exists_of_spec
        (fft.lanes e t he v3 0#usize c R 0#usize mu (u13.wf hv) hmu hc hRc
          (by rw [u13.1, hn]; omega) (by omega))
      have u17 := u13.trans u7
      obtain ⟨x', f1, f2, f3⟩ := fin v7 u17 (by
        intro k hk
        have a1 := m1 k hk
        have a2 := m2 k (by rw [u1.lanes]; exact hk)
        have a3 := m3 k (by rw [u12.lanes]; exact hk)
        have a7 := m7 k (by rw [u13.lanes]; exact hk)
        simp only [hz0, Std.bind_ok] at a1 a2 a3 a7
        unfold formal.environment.model.schedule.encode_high
          formal.environment.model.schedule.encode_high_full_chunks
        simp only [model_pow_ok R c mu h.chunk, em', Std.bind_ok, a1, a2]
        rw [ite_eq_left (by exact hbig)]
        simp only [a3, e4, Std.bind_ok, uncurry_apply_pair]
        rw [ite_eq_right (by exact hl0)]
        simp only [a7, Std.bind_ok])
      have e9' : engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.fft
        e (⟨v3.shard_count, v3.shard_chunk_count, v3.data⟩ : View) 0#usize c R 0#usize = _ := e9
      simp only [Std.bind_ok, uncurry_apply_pair]
      rw [e9']
      simp only [Std.bind_ok, uncurry_apply_pair, k1 _, k2 _, k3, k7 _]
      have hbk' := hbk v7 u17
      rw [hbk', f1]
      simp only [Std.bind_ok, encoder_result.EncoderResult.new, uncurry_apply_pair]
      exact ⟨x', _, rfl, f2, f3⟩
  · rw [ite_eq_right (by exact hbig)]
    obtain ⟨⟨v7, b7⟩, e9, u7, k7, m7⟩ := exists_of_spec
      (fft.lanes e t he v2 0#usize c R 0#usize mu (u12.wf hv) hmu hc hRc
        (by rw [u12.1, hn]; omega) (by omega))
    have u17 := u12.trans u7
    obtain ⟨x', f1, f2, f3⟩ := fin v7 u17 (by
      intro k hk
      have a1 := m1 k hk
      have a2 := m2 k (by rw [u1.lanes]; exact hk)
      have a7 := m7 k (by rw [u12.lanes]; exact hk)
      simp only [hz0, Std.bind_ok] at a1 a2 a7
      unfold formal.environment.model.schedule.encode_high
      simp only [model_pow_ok R c mu h.chunk, em', Std.bind_ok, a1, a2]
      rw [ite_eq_right (by exact hbig)]
      simp only [a7, Std.bind_ok])
    have e9' : engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.fft
      e v2 0#usize c R 0#usize = _ := e9
    rw [e9']
    simp only [Std.bind_ok, uncurry_apply_pair, k1 _, k2 _, k7 _]
    have hbk' := hbk v7 u17
    rw [hbk', f1]
    simp only [Std.bind_ok, encoder_result.EncoderResult.new, uncurry_apply_pair]
    exact ⟨x', _, rfl, f2, f3⟩

/-! ## The shards -/

/-- What the claims' `encode_high_shards` returns, for supported counts and a size that fits. It is `none`
exactly when an original has another size. -/
theorem encode_high_shards_ok (originals : Slice (alloc.vec.Vec Std.U8)) (O R B c n w : Std.Usize)
    (mu : Nat) (hO : O.val = originals.val.length) (h : Cfg R O c n mu)
    (hf : Fits n.val B.val w.val) :
    ∃ r, formal.environment.codec.encode_high_shards originals R B = .ok r ∧
      (r = none → ∃ j < originals.val.length, (origs originals j).length ≠ B.val) ∧
      ∀ rec, r = some rec → (∀ j < originals.val.length, (origs originals j).length = B.val) ∧
        rec.val.length = R.val ∧ (∀ i < R.val, (rec.val[i]!).val.length = B.val) ∧
        ∀ (t : ExpLog) (sk : SkewT), formal.environment.model.tables.new_exp_log = .ok t →
          formal.environment.model.tables.new_skew t.exp t.log = .ok sk →
          ∀ k < B.val / 2, ∀ el : alloc.vec.Vec Std.U16, el.val.length = n.val →
            (∀ j < n.val, el.val[j]! =
              if j < originals.val.length then byteElem (origs originals j) k else 0#u16) →
            ∃ m, formal.environment.model.schedule.encode_high WInst
                { elements := { data := el, exp := t.exp, log := t.log }, skew := sk } O R =
                .ok m ∧ m.elements.data.val.length = n.val ∧
              ∀ i < R.val, m.elements.data.val[i]! = byteElem (rec.val[i]!).val k := by
  obtain ⟨e, t, _, e1, he⟩ := scalar_new_ok
  obtain ⟨x, e2, w1, r1, h1⟩ := new_ok e O R B c n w mu (origs originals) h hf
  have hOn : O.val ≤ n.val := h.le
  have hRn : R.val ≤ n.val := h.A_le
  have hOl : Slice.len originals = O := UScalar.eq_of_val_eq (by rw [hO]; simp)
  obtain ⟨x1, b, e3, g1, g2⟩ := add_loop_ok _ { engine := e, work := x } originals 0#usize O R B n w
    rfl (Nat.zero_le _) hO hOn w1 hf r1 h1 (fun j hj => absurd hj (Nat.not_lt_zero j))
  unfold formal.environment.codec.encode_high_shards formal.environment.codec.add_originals_high
  simp only [hOl, e1, e2, e3, Std.bind_ok, uncurry_apply_pair]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨none, rfl, fun _ => g2 rfl, fun rec hrec => by simp at hrec⟩
  | true =>
    obtain ⟨w2, r2, h2, hall⟩ := g1 rfl
    obtain ⟨x2, back, e4, w3, h3⟩ := encode_ok e t he x1 O R B c n w mu h w2 hf r2
    obtain ⟨rec, bk, e5, l1, l2⟩ := recovery_shards_ok x2 O R B n w w3 hf hRn
    obtain ⟨y, e6⟩ := drop_glue_ok { work := x2 }
    have e4' : rate.rate_high.HighRateEncoder.encode SInst
      { engine := { mul16 := e.mul16, skew := e.skew }, work := x1 } = _ := e4
    simp only [ite_true]
    rw [e4']
    simp only [Std.bind_ok, uncurry_apply_pair, e5, e6]
    refine ⟨some rec, rfl, fun h => by simp at h, fun rec' hrec => ?_⟩
    obtain rfl : rec = rec' := by simpa using hrec
    refine ⟨hall, l1, fun i hi => ?_, fun t' sk ht hsk k hk el hel hev => ?_⟩
    · rw [l2 i hi]
      apply shardBytes_length _ _ _ w3.wf
      · show i < x2.shards.shard_count.val
        rw [w3.count]
        omega
      · show _ ≤ 64 * x2.shards.shard_chunk_count.val
        rw [w3.chunks]
        exact hf.le
    · obtain rfl : t = t' := by
        have := he.tables
        rw [ht, Result.ok.injEq] at this
        exact this.symm
      obtain rfl : e.skew = sk := by
        have := he.skew
        rw [hsk, Result.ok.injEq] at this
        exact this.symm
      obtain ⟨m, e7, hml, h7⟩ := h3 k hk
      rw [h2.lane w2 hf k hk el hel hev]
      exact ⟨m, e7, hml, fun i hi => by rw [h7 i hi, l2 i hi]⟩

/-! ## The claim -/

theorem high_rate_encoder_matches_schedule_true
    (input : formal.claims.inputs.HighRateEncoderMatchesSchedule) :
    formal.claims.high_rate_encoder_matches_schedule input = RustM.ok true := by
  obtain ⟨originals, R, B, i, k⟩ := input
  unfold formal.claims.high_rate_encoder_matches_schedule
  simp only [alloc.vec.Vec.as_slice, Std.bind_ok]
  generalize alloc.vec.Vec.deref originals = s
  obtain ⟨O, hOl⟩ : ∃ O, Slice.len s = O := ⟨_, rfl⟩
  have hO : O.val = s.val.length := by rw [← hOl]; simp
  rw [hOl]
  obtain ⟨b, e0, hsup⟩ := exists_of_spec (high_encode.high_supports.spec O R)
  rw [e0]
  simp only [Std.bind_ok]
  cases b with
  | false => simp only [Bool.false_eq_true, ite_false]
  | true =>
  obtain ⟨c, n, mu, e1, h⟩ := high_cfg O R e0
  obtain ⟨b1, e2, hall⟩ := all_of_size_loop_ok _ s B 0#usize rfl
  simp only [ite_true, formal.environment.codec.all_of_size, e2, Std.bind_ok]
  cases b1 with
  | false => simp only [Bool.false_eq_true, ite_false]
  | true =>
  obtain ⟨b2, e3, hfit⟩ := shard_size_fits_ok n B h.n_pos
  simp only [ite_true, e1, e3, Std.bind_ok]
  cases b2 with
  | false => simp only [Bool.false_eq_true, ite_false]
  | true =>
  obtain ⟨w, hf⟩ := hfit rfl
  obtain ⟨r, e4, hnone, hsome⟩ := encode_high_shards_ok s O R B c n w mu hO h hf
  simp only [ite_true, e4, Std.bind_ok]
  cases r with
  | none =>
    obtain ⟨j, hj, hne⟩ := hnone rfl
    exact absurd (hall rfl j (Nat.zero_le _) hj) hne
  | some rec =>
  obtain ⟨hB, hl, hlb, hm⟩ := hsome rec rfl
  dsimp only
  by_cases hi : i.val < R.val
  · rw [ite_eq_right (by scalar_tac)]
    obtain ⟨hb, e5, hhb⟩ := div_ok B 2#usize (by decide)
    have hhb' : hb.val = B.val / 2 := hhb
    simp only [e5, Std.bind_ok]
    by_cases hk : k.val < hb.val
    · rw [ite_eq_right (by scalar_tac)]
      obtain ⟨en, t, _, _, he⟩ := scalar_new_ok
      obtain ⟨el, e6, l1, l2⟩ := shard_elements_loop_ok _ s B k n 0#usize (alloc.vec.Vec.new Std.U16)
        rfl (Nat.zero_le _) hB hf.even (by omega) rfl (fun j hj => absurd hj (Nat.not_lt_zero j))
      obtain ⟨m, e7, hmn, h7⟩ := hm t en.skew he.tables he.skew k.val (by omega) el l1 l2
      have hv : (alloc.vec.Vec.deref rec.val[i.val]!).val = (rec.val[i.val]!).val := by
        unfold alloc.vec.Vec.deref
        rw [Slice.from_val]
      have e8 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) rec i = .ok rec.val[i.val]! := by
        apply ok_of_spec
        step as ⟨y, hy⟩
        rw [hy, getElem!_pos rec.val i.val (by omega)]
      have hml : i.val < m.elements.data.val.length := by
        have := h.A_le
        omega
      simp only [he.tables, he.skew, formal.environment.codec.shard_elements, e6,
        formal.environment.model.rate.ElementWork.new, Std.bind_ok]
      rw [e7]
      simp only [Std.bind_ok]
      rw [e8]
      simp only [Std.bind_ok]
      rw [shard_element_ok _ k (by rw [hv, hlb _ hi]; exact hf.even)
        (by rw [hv, hlb _ hi]; omega), hv, vidx_ok _ _ hml, h7 i.val hi]
      simp only [Std.bind_ok, decide_true]
    · rw [ite_eq_left (by scalar_tac)]
  · rw [ite_eq_left (by scalar_tac)]

end
end
end commonware_cryptography.reed_solomon.production.enc_high
