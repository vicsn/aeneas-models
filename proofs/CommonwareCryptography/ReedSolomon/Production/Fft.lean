module
public import CommonwareCryptography.ReedSolomon.Production.Butterflies

/-! # `Scalar`'s FFT

The loops of production's `fft_private` run the model's schedule on every lane: `fft.lanes` and
`fft_skew_end.lanes`. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck commonware_cryptography.reed_solomon.reference
@[expose] public section
noncomputable section

/-! ## Arithmetic of the schedule -/

theorem ult (x y : Std.Usize) (h : x.val < y.val) : x < y := h

theorem ult_not (x y : Std.Usize) (h : ¬ x.val < y.val) : ¬ x < y := h

theorem ule (x y : Std.Usize) (h : x.val ≤ y.val) : x ≤ y := h

theorem ule_not (x y : Std.Usize) (h : ¬ x.val ≤ y.val) : ¬ x ≤ y := h

theorem next_block (D S r : Nat) (hr : D ∣ r) (hS : D ∣ S) (h : r < S) : r + D ≤ S := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hS
  have hab : a < b := Nat.lt_of_mul_lt_mul_left h
  have := Nat.mul_le_mul_left D (show a + 1 ≤ b from hab)
  rwa [Nat.mul_add, Nat.mul_one] at this

theorem skew_ok (s : SkewT) (i : Std.Usize) (h : i.val < 65535) :
    Array.index_usize s i = .ok s.val[i.val]! := by
  have hl : s.val.length = 65535 := by simp
  apply ok_of_spec
  apply WP.spec_mono (Array.index_usize_spec s i (by show _ < s.val.length; omega))
  intro x hx
  rw [hx, getElem!_pos s.val i.val (by omega)]

theorem shr2_ok (x : Std.Usize) : ∃ z : Std.Usize, (x >>> 2#i32 : RustM Std.Usize) = .ok z ∧
    z.val = x.val / 4 := by
  have h : (x >>> 2#i32 : RustM Std.Usize) ⦃ z => z.val = x.val >>> 2 ⦄ := by
    have hnb := numBits_ge
    step as ⟨z, hz⟩
    exact hz
  obtain ⟨z, h1, h2⟩ := exists_of_spec h
  exact ⟨z, h1, by rw [h2, Nat.shiftRight_eq_div_pow]⟩

/-! ## The passes -/

theorem fft_inner (e : Eng) (t : ExpLog) (he : EngineOk e t) (n : Nat) (v : View)
    (iter : core.ops.range.Range Std.Usize) (back : Slice Chunk → Slice Chunk)
    (pos dist r : Std.Usize) (l01 l02 l23 : Std.U16) (hv : WF v)
    (hn : iter.end.val - iter.start.val = n) (hend : iter.end.val = r.val + dist.val)
    (hd : 0 < dist.val) (hr : r.val ≤ iter.start.val)
    (hb : pos.val + r.val + 4 * dist.val ≤ v.shard_count.val) :
    ∃ v', engine.engine_scalar.Scalar.fft_private_loop0_loop0_loop0 e iter back v.shard_count
        v.shard_chunk_count v.data pos dist l01 l02 l23 =
          .ok (v'.shard_count, v'.shard_chunk_count, v'.data, back) ∧ Upd v v' ∧
      ∀ k < lanes v, lawful.environment.model.transform.fft_passes_loop0_loop0_loop0 QInst
        (els t v k) pos dist r l01 l02 l23 iter.start = .ok (els t v' k) := by
  have hmax := v.shard_count.hBounds
  obtain ⟨j, hj, hjv⟩ := add_ok r dist (by scalar_tac)
  induction n generalizing v iter with
  | zero =>
    refine ⟨v, ?_, Upd.refl v, fun k hk => ?_⟩
    · unfold engine.engine_scalar.Scalar.fft_private_loop0_loop0_loop0
      rw [range_next_none iter (by omega)]
      simp only [Std.bind_ok, uncurry_apply_pair]
    · unfold lawful.environment.model.transform.fft_passes_loop0_loop0_loop0
      rw [hj]
      simp only [Std.bind_ok]
      rw [ite_eq_right (ult_not iter.start j (by omega))]
  | succ n ih =>
    obtain ⟨s, hs, hnext⟩ := range_next_some iter (by omega)
    obtain ⟨p, hp, hpv⟩ := add_ok pos iter.start (by scalar_tac)
    obtain ⟨v1, bk, e1, u1, b1, m1⟩ := fft_quad_ok e t he v p dist l01 l23 l02 hv hd (by omega)
    obtain ⟨v2, e2, u2, m2⟩ := ih v1 { start := s, «end» := iter.end } (u1.wf hv)
      (by dsimp only; omega) hend (by dsimp only; omega) (by rw [u1.1]; exact hb)
      (by rw [u1.1]; exact hmax)
    refine ⟨v2, ?_, u1.trans u2, fun k hk => ?_⟩
    · unfold engine.engine_scalar.Scalar.fft_private_loop0_loop0_loop0
      rw [hnext]
      simp only [Std.bind_ok, uncurry_apply_pair, hp]
      rw [e1]
      simp only [Std.bind_ok, uncurry_apply_pair, b1.data]
      exact e2
    · unfold lawful.environment.model.transform.fft_passes_loop0_loop0_loop0
      rw [hj]
      simp only [Std.bind_ok]
      obtain ⟨s', hs', hsv'⟩ := add_ok iter.start 1#usize (by scalar_tac)
      have : s' = s := UScalar.eq_of_val_eq (by rw [hsv', hs]; rfl)
      subst this
      rw [ite_eq_left (ult iter.start j (by omega)), hp]
      simp only [Std.bind_ok]
      rw [m1 k hk]
      simp only [Std.bind_ok, hs']
      exact m2 k (by rw [u1.lanes]; exact hk)

theorem fft_mid (e : Eng) (t : ExpLog) (he : EngineOk e t) (n : Nat) (v : View)
    (back : Slice Chunk → Slice Chunk) (pos trunc delta dist4 dist r : Std.Usize) (S : Nat)
    (hv : WF v) (hn : trunc.val - r.val ≤ n) (hd : 0 < dist.val) (h4 : dist4.val = 4 * dist.val)
    (hS : dist4.val ∣ S) (hr : dist4.val ∣ r.val) (ht : trunc.val ≤ S)
    (hlen : pos.val + S ≤ v.shard_count.val) (hdel : delta.val + S ≤ 65536) :
    ∃ v', engine.engine_scalar.Scalar.fft_private_loop0_loop0 e back v.shard_count
        v.shard_chunk_count v.data pos trunc delta dist4 dist r =
          .ok (v'.shard_count, v'.shard_chunk_count, v'.data, back) ∧ Upd v v' ∧
      ∀ k < lanes v, lawful.environment.model.transform.fft_passes_loop0_loop0 QInst
        (els t v k) e.skew pos trunc delta dist4 dist r = .ok (els t v' k) := by
  have hmax := max_ge
  induction n generalizing v r with
  | zero =>
    refine ⟨v, ?_, Upd.refl v, fun k hk => ?_⟩
    · unfold engine.engine_scalar.Scalar.fft_private_loop0_loop0
      rw [ite_eq_right (ult_not r trunc (by omega))]
    · unfold lawful.environment.model.transform.fft_passes_loop0_loop0
      rw [ite_eq_right (ult_not r trunc (by omega))]
  | succ n ih =>
    by_cases hlt : r.val < trunc.val
    · have hblk := next_block _ _ _ hr hS (by omega)
      obtain ⟨i2, h2, h2v⟩ := add_ok r dist (by omega)
      obtain ⟨i3, h3, h3v⟩ := add_ok i2 delta (by omega)
      obtain ⟨base, h5, h5v⟩ := sub_ok i3 1#usize (by scalar_tac)
      have h5v' : base.val = i3.val - 1 := h5v
      obtain ⟨i4, h6, h6v⟩ := add_ok base dist (by omega)
      obtain ⟨i5, h7, h7v⟩ := mul_ok dist 2#usize (by show dist.val * 2 ≤ _; omega)
      have h7v' : i5.val = dist.val * 2 := h7v
      obtain ⟨i6, h8, h8v⟩ := add_ok base i5 (by omega)
      obtain ⟨r1, h9, h9v⟩ := add_ok r dist4 (by omega)
      have g1 := skew_ok e.skew base (by omega)
      have g2 := skew_ok e.skew i4 (by omega)
      have g3 := skew_ok e.skew i6 (by omega)
      obtain ⟨v1, e1, u1, m1⟩ := fft_inner e t he _ v { start := r, «end» := i2 } (fun s => s)
        pos dist r e.skew.val[base.val]! e.skew.val[i4.val]! e.skew.val[i6.val]! hv rfl h2v hd
        (Nat.le_refl _) (by omega)
      obtain ⟨v2, e2, u2, m2⟩ := ih v1 r1 (u1.wf hv) (by omega)
        (by rw [h9v]; exact Nat.dvd_add hr (Nat.dvd_refl _)) (by rw [u1.1]; exact hlen)
      refine ⟨v2, ?_, u1.trans u2, fun k hk => ?_⟩
      · unfold engine.engine_scalar.Scalar.fft_private_loop0_loop0
        rw [ite_eq_left (ult r trunc hlt)]
        simp only [Std.bind_ok, h2, h3, h5, h6, h7, h8, h9, g1, g2, g3, e1, uncurry_apply_pair]
        exact e2
      · unfold lawful.environment.model.transform.fft_passes_loop0_loop0
        rw [ite_eq_left (ult r trunc hlt)]
        have m1' := m1 k hk
        simp only [Std.bind_ok, h2, h3, h5, h6, h7, h8, h9, g1, g2, g3, m1']
        exact m2 k (by rw [u1.lanes]; exact hk)
    · refine ⟨v, ?_, Upd.refl v, fun k hk => ?_⟩
      · unfold engine.engine_scalar.Scalar.fft_private_loop0_loop0
        rw [ite_eq_right (ult_not r trunc hlt)]
      · unfold lawful.environment.model.transform.fft_passes_loop0_loop0
        rw [ite_eq_right (ult_not r trunc hlt)]

theorem usize_ne_zero (x : Std.Usize) : (x != 0#usize) = true ↔ 0 < x.val := by
  rw [bne_iff_ne]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos x.val with h0 | h0
    · exact absurd (UScalar.eq_of_val_eq h0) h
    · exact h0
  · rintro h rfl
    exact absurd h (Nat.lt_irrefl 0)

theorem fft_outer (e : Eng) (t : ExpLog) (he : EngineOk e t) (j : Nat) (v : View)
    (back : Slice Chunk → Slice Chunk) (pos trunc delta dist4 dist : Std.Usize) (S : Nat)
    (hv : WF v) (hj : dist4.val = 2 ^ j) (h4 : dist.val = dist4.val / 4)
    (hS : dist4.val ∣ S) (ht : trunc.val ≤ S)
    (hlen : pos.val + S ≤ v.shard_count.val) (hdel : S = 1 ∨ delta.val + S ≤ 65536) :
    ∃ v' d, engine.engine_scalar.Scalar.fft_private_loop0 e back v.shard_count
        v.shard_chunk_count v.data pos trunc delta dist4 dist =
          .ok (v'.shard_count, v'.shard_chunk_count, v'.data, d, back) ∧ Upd v v' ∧ d.val ∣ S ∧
      ∀ k < lanes v, lawful.environment.model.transform.fft_passes_loop0 QInst
        (els t v k) e.skew pos trunc delta dist4 dist = .ok (d, els t v' k) := by
  induction j using Nat.strong_induction_on generalizing v dist4 dist with
  | _ j ih =>
    by_cases h0 : 0 < dist.val
    · have hj2 : 2 ≤ j := by
        rcases Nat.lt_or_ge j 2 with h | h
        · have : 2 ^ j ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · exact h
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      have hp : (2 : Nat) ^ (i + 2) = 4 * 2 ^ i := by rw [Nat.pow_add]; omega
      have hdi : dist.val = 2 ^ i := by omega
      have h4' : dist4.val = 4 * dist.val := by omega
      have hS1 : S ≠ 1 := by
        rintro rfl
        have := Nat.le_of_dvd (by decide) hS
        omega
      obtain ⟨v1, e1, u1, m1⟩ := fft_mid e t he _ v (fun s => s) pos trunc delta dist4 dist 0#usize
        S hv (Nat.le_refl _) h0 h4' hS (Nat.dvd_zero _) ht hlen (by omega)
      obtain ⟨d1, h1, h1v⟩ := shr2_ok dist
      obtain ⟨v2, d, e2, u2, hd, m2⟩ := ih i (by omega) v1 dist d1 (u1.wf hv) hdi h1v
        (Nat.dvd_trans ⟨4, by omega⟩ hS) (by rw [u1.1]; exact hlen)
      refine ⟨v2, d, ?_, u1.trans u2, hd, fun k hk => ?_⟩
      · unfold engine.engine_scalar.Scalar.fft_private_loop0
        rw [ite_eq_left ((usize_ne_zero dist).mpr h0)]
        simp only [Std.bind_ok, e1, h1, uncurry_apply_pair]
        exact e2
      · unfold lawful.environment.model.transform.fft_passes_loop0
        rw [ite_eq_left ((usize_ne_zero dist).mpr h0)]
        have m1' := m1 k hk
        simp only [Std.bind_ok, m1', h1]
        exact m2 k (by rw [u1.lanes]; exact hk)
    · refine ⟨v, dist4, ?_, Upd.refl v, hS, fun k hk => ?_⟩
      · unfold engine.engine_scalar.Scalar.fft_private_loop0
        rw [ite_eq_right (fun h => h0 ((usize_ne_zero dist).mp h))]
      · unfold lawful.environment.model.transform.fft_passes_loop0
        rw [ite_eq_right (fun h => h0 ((usize_ne_zero dist).mp h))]

/-! ## The last layer -/

theorem fft_pair_ok (e : Eng) (t : ExpLog) (he : EngineOk e t) (v : View) (x y : Std.Usize)
    (l : Std.U16) (s0 s1 : Slice Chunk) (hv : WF v) (hxy : x.val < y.val)
    (hy : y.val < v.shard_count.val) (i0 : IsShard v x.val s0) (i1 : IsShard v y.val s1) :
    ∃ a b, pfbf e s0 s1 l = .ok (a, b) ∧ a.val.length = v.shard_chunk_count.val ∧
      b.val.length = v.shard_chunk_count.val ∧ ∀ k < lanes v,
        mfbf (els t v k) x y l = .ok (els t (put (put v x.val a) y.val b) k) := by
  obtain ⟨a, b, f, la, lb, r⟩ := pfbf_ok e t he s0 s1 l _ i0.1 i1.1
  refine ⟨a, b, f, la, lb, fun k hk => ?_⟩
  have w0 := (put_upd v x.val a).wf hv
  apply mfbf_ok t v _ k x y l (by omega) hy (by omega) ((put_upd _ _ _).trans (put_upd _ _ _))
  intro i _
  obtain ⟨r1, r2⟩ := r k hk
  rw [laneV_put _ y.val b w0 hy lb k hk, laneV_put _ x.val a hv (by omega) la k hk,
    ← i0.elem k hk, ← i1.elem k hk, ← r1, r2, ← r1]
  by_cases h : i = y.val
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem fft_last (e : Eng) (t : ExpLog) (he : EngineOk e t) (n : Nat) (v : View)
    (back : View → Slice Chunk) (pos trunc delta r : Std.Usize) (S : Nat)
    (hv : WF v) (hn : trunc.val - r.val ≤ n) (hS : 2 ∣ S) (hr : 2 ∣ r.val) (ht : trunc.val ≤ S)
    (hlen : pos.val + S ≤ v.shard_count.val) (hdel : delta.val + S ≤ 65536) :
    ∃ v', engine.engine_scalar.Scalar.fft_private_loop1 e back v pos trunc delta r =
          .ok (v'.shard_count, v'.shard_chunk_count, v'.data,
            fun s => back { v with data := s }) ∧ Upd v v' ∧
      ∀ k < lanes v, lawful.environment.model.transform.fft_last_layer_loop BInst
        (els t v k) e.skew pos trunc delta r = .ok (els t v' k) := by
  have hmax := max_ge
  have hc := v.shard_count.hBounds
  induction n generalizing v r back with
  | zero =>
    refine ⟨v, ?_, Upd.refl v, fun k hk => ?_⟩
    · unfold engine.engine_scalar.Scalar.fft_private_loop1
      rw [ite_eq_right (ult_not r trunc (by omega))]
    · unfold lawful.environment.model.transform.fft_last_layer_loop
      rw [ite_eq_right (ult_not r trunc (by omega))]
  | succ n ih =>
    by_cases hlt : r.val < trunc.val
    · have hblk := next_block _ _ _ hr hS (by omega)
      obtain ⟨i, h1, h1v⟩ := add_ok r delta (by omega)
      have g1 := skew_ok e.skew i (by omega)
      obtain ⟨x, h2, h2v⟩ := add_ok pos r (by scalar_tac)
      obtain ⟨y, h3, h3v⟩ := add_ok x 1#usize (by scalar_tac)
      have h3v' : y.val = x.val + 1 := h3v
      obtain ⟨r1, h4, h4v⟩ := add_ok r 2#usize (by show r.val + 2 ≤ _; omega)
      have h4v' : r1.val = r.val + 2 := h4v
      obtain ⟨s0, s1, bk, bk1, e0, i0, i1, hb, hb1⟩ := dist2_ok v x 1#usize hv (by decide)
        (by show x.val + 1 < _; omega)
      rw [show x.val + (1#usize).val = y.val from h3v.symm] at i1 hb
      generalize hl : e.skew.val[i.val]! = l at g1
      obtain ⟨a, b, f, la, lb, m1⟩ := fft_pair_ok e t he v x y l s0 s1 hv (by omega) (by omega)
        i0 i1
      have u1 : Upd v (put (put v x.val a) y.val b) := (put_upd _ _ _).trans (put_upd _ _ _)
      obtain ⟨v2, e2, u2, m2⟩ := ih (put (put v x.val a) y.val b)
        (fun srm => back { v with data := srm.data }) r1 (u1.wf hv) (by omega)
        (by omega) hlen hc
      refine ⟨v2, ?_, u1.trans u2, fun k hk => ?_⟩
      · unfold engine.engine_scalar.Scalar.fft_private_loop1
        rw [ite_eq_left (ult r trunc hlt)]
        unfold pfbf at f
        simp only [Std.bind_ok, h1, g1, h2, e0, uncurry_apply_pair, f, h4, hb1.data]
        rw [hb a b la lb]
        exact e2
      · unfold lawful.environment.model.transform.fft_last_layer_loop
        rw [ite_eq_left (ult r trunc hlt)]
        have m1' := m1 k hk
        unfold mfbf at m1'
        simp only [Std.bind_ok, h1, g1, h2, h3, m1', h4]
        exact m2 k (by rw [u1.lanes]; exact hk)
    · refine ⟨v, ?_, Upd.refl v, fun k hk => ?_⟩
      · unfold engine.engine_scalar.Scalar.fft_private_loop1
        rw [ite_eq_right (ult_not r trunc hlt)]
      · unfold lawful.environment.model.transform.fft_last_layer_loop
        rw [ite_eq_right (ult_not r trunc hlt)]

/-! ## The transform -/

theorem fft_private_ok (e : Eng) (t : ExpLog) (he : EngineOk e t) (v : View)
    (pos size trunc delta : Std.Usize) (j : Nat) (hv : WF v)
    (hsize : size.val = 2 ^ j) (htr : trunc.val ≤ size.val)
    (hlen : pos.val + size.val ≤ v.shard_count.val)
    (hbound : size.val = 1 ∨ delta.val + size.val ≤ 65536) :
    ∃ v' back, engine.engine_scalar.Scalar.fft_private e v pos size trunc delta =
        .ok (v', back) ∧ Upd v v' ∧ Back v back ∧ ∀ k < lanes v,
      lawful.environment.model.transform.fft QInst (els t v k) e.skew pos size trunc delta =
        .ok (els t v' k) := by
  obtain ⟨d, h1, h1v⟩ := shr2_ok size
  obtain ⟨v1, d4, e1, u1, hd, m1⟩ := fft_outer e t he j v (fun s => s) pos trunc delta size d
    size.val hv hsize h1v (Nat.dvd_refl _) htr hlen hbound
  by_cases h2 : d4 = 2#usize
  · subst h2
    have hS1 : size.val ≠ 1 := by
      intro h
      rw [h] at hd
      exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)
    obtain ⟨v2, e2, u2, m2⟩ := fft_last e t he _ v1 (fun srm => srm.data) pos trunc delta 0#usize
      size.val (u1.wf hv) (Nat.le_refl _) hd (Nat.dvd_zero _) htr (by rw [u1.1]; exact hlen)
      (by omega)
    refine ⟨v2, fun u => { v with data := u.data }, ?_, u1.trans u2, fun _ => rfl, fun k hk => ?_⟩
    · unfold engine.engine_scalar.Scalar.fft_private
      simp only [Std.bind_ok, h1, e1, uncurry_apply_pair, ite_true]
      have e2' : engine.engine_scalar.Scalar.fft_private_loop1 e (fun srm => srm.data)
        { shard_count := v1.shard_count, shard_chunk_count := v1.shard_chunk_count,
          data := v1.data } pos trunc delta 0#usize = _ := e2
      rw [e2']
      simp only [Std.bind_ok, uncurry_apply_pair]
    · unfold lawful.environment.model.transform.fft lawful.environment.model.transform.fft_passes
      have m1' := m1 k hk
      simp only [Std.bind_ok, h1, m1', uncurry_apply_pair, ite_true]
      exact m2 k (by rw [u1.lanes]; exact hk)
  · refine ⟨v1, fun u => { v with data := u.data }, ?_, u1, fun _ => rfl, fun k hk => ?_⟩
    · unfold engine.engine_scalar.Scalar.fft_private
      simp only [Std.bind_ok, h1, e1, uncurry_apply_pair, h2, ite_false]
    · unfold lawful.environment.model.transform.fft lawful.environment.model.transform.fft_passes
      have m1' := m1 k hk
      simp only [Std.bind_ok, h1, m1', uncurry_apply_pair, h2, ite_false]

theorem pow_two_is (k : Nat) : (2 ^ k).isPowerOfTwo := by
  induction k with
  | zero => exact Nat.isPowerOfTwo_one
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo ih

/-- Production's checks pass under the hypotheses of the transforms. -/
theorem validate_ok (v : View) (pos size trunc delta : Std.Usize) (k : Nat) (hk : k ≤ 16)
    (hsize : size.val = 2 ^ k) (htr : trunc.val ≤ size.val)
    (hlen : pos.val + size.val ≤ v.shard_count.val)
    (hbound : size.val = 1 ∨ delta.val + size.val ≤ 65536) :
    engine.validate_transform v pos size trunc delta = .ok () := by
  have hle : size.val ≤ 65536 := by
    rw [hsize]
    exact Nat.pow_le_pow_right (by decide) hk
  unfold engine.validate_transform
  have hp : core.num.Usize.is_power_of_two size = .ok true := by
    apply ok_of_spec
    apply WP.spec_mono (core.num.Usize.is_power_of_two.spec size)
    intro b hb
    have : size.val.isPowerOfTwo := by
      rw [hsize]
      exact pow_two_is k
    rw [hb]
    simpa using this
  obtain ⟨i, h1, h1v⟩ := sub_ok v.shard_count pos (by omega)
  simp only [hp, Std.bind_ok, engine.GF_ORDER, len_eq]
  rw [massert_ok _ trivial, massert_ok _ (ule size 65536#usize hle),
    massert_ok _ (ule trunc size htr),
    massert_ok _ (ule pos v.shard_count (by omega))]
  simp only [Std.bind_ok, h1]
  rw [massert_ok _ (ule size i (by omega))]
  simp only [Std.bind_ok]
  by_cases h : size = 1#usize
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have hne : size.val ≠ 1 := fun h' => h (UScalar.eq_of_val_eq h')
    obtain ⟨z, h2, h2v⟩ := sub_ok 65536#usize size hle
    have h2v' : z.val = 65536 - size.val := h2v
    rw [h2]
    simp only [Std.bind_ok]
    rw [massert_ok _ (ule delta z (by omega))]

/-- `Scalar::fft` is the model's `fft` on every lane. -/
theorem fft.lanes (e : Eng) (t : ExpLog) (he : EngineOk e t) (v : View)
    (pos size trunc delta : Std.Usize) (k : Nat) (hv : WF v) (hk : k ≤ 16)
    (hsize : size.val = 2 ^ k) (htr : trunc.val ≤ size.val)
    (hlen : pos.val + size.val ≤ v.shard_count.val)
    (hbound : size.val = 1 ∨ delta.val + size.val ≤ 65536) :
    SInst.fft e v pos size trunc delta ⦃ v' back => Upd v v' ∧ Back v back ∧
      Refines t e.skew v v' (fun x => WInst.fft x pos size trunc delta) ⦄ := by
  show engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.fft
    e v pos size trunc delta ⦃ _ ⦄
  unfold engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.fft
  obtain ⟨v', back, e1, u, hb, m⟩ := fft_private_ok e t he v pos size trunc delta k hv hsize htr
    hlen hbound
  rw [validate_ok v pos size trunc delta k hk hsize htr hlen hbound]
  simp only [Std.bind_ok, e1, uncurry_apply_pair, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨u, fun x => ?_, fun i hi => ?_⟩
  · simp only [hb.data]
  · show lawful.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonLawfulEnvironmentModelScheduleWork.fft
      (work t e.skew v i) pos size trunc delta = _
    unfold lawful.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonLawfulEnvironmentModelScheduleWork.fft
    have := m i hi
    simp only [work, this, Std.bind_ok]

/-- `utils::fft_skew_end`: `fft` with `delta = pos + size`. The model computes the same sum. -/
theorem fft_skew_end.lanes (e : Eng) (t : ExpLog) (he : EngineOk e t) (v : View)
    (pos size trunc : Std.Usize) (k : Nat) (hv : WF v) (hk : k ≤ 16)
    (hsize : size.val = 2 ^ k) (htr : trunc.val ≤ size.val)
    (hlen : pos.val + size.val ≤ v.shard_count.val)
    (hbound : size.val = 1 ∨ pos.val + size.val + size.val ≤ 65536) :
    engine.utils.fft_skew_end SInst e v pos size trunc ⦃ v' back => Upd v v' ∧ Back v back ∧
      Refines t e.skew v v' (fun x => do let d ← pos + size; WInst.fft x pos size trunc d) ⦄ := by
  have hc := v.shard_count.hBounds
  obtain ⟨d, h1, h1v⟩ := add_ok pos size (by scalar_tac)
  obtain ⟨⟨v', back⟩, e1, h2⟩ := exists_of_spec (fft.lanes e t he v pos size trunc d k hv hk hsize
    htr hlen (by omega))
  obtain ⟨u, hb, m⟩ := h2
  unfold engine.utils.fft_skew_end
  simp only [Std.bind_ok, h1]
  have e1' : engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.fft
    e v pos size trunc d = .ok (v', back) := e1
  rw [e1']
  simp only [Std.bind_ok, uncurry_apply_pair, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨u, fun x => ?_, fun i hi => ?_⟩
  · simp only [hb.data]
  · exact m i hi

end
end
end commonware_cryptography.reed_solomon.production
