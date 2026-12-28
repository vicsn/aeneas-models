module
public import CommonwareCryptography.ReedSolomon.Production.Fft

/-! # `Scalar`'s IFFT

The loops of production's `ifft_private` run the model's schedule on every lane: `ifft.lanes` and
`ifft_skew_end.lanes`. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck commonware_cryptography.reed_solomon.reference
@[expose] public section
noncomputable section

theorem shl2_ok (x : Std.Usize) (h : x.val ≤ 65536) :
    ∃ z : Std.Usize, (x <<< 2#i32 : RustM Std.Usize) = .ok z ∧ z.val = 4 * x.val := by
  have h' : (x <<< 2#i32 : RustM Std.Usize) ⦃ z => z.val = x.val <<< 2 % Usize.size ⦄ := by
    have hnb := numBits_ge
    step as ⟨z, hz⟩
    exact hz
  obtain ⟨z, h1, h2⟩ := exists_of_spec h'
  refine ⟨z, h1, ?_⟩
  have hs : 4294967296 ≤ Usize.size := by scalar_tac
  rw [h2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## The passes -/

theorem ifft_inner (e : Eng) (t : ExpLog) (he : EngineOk e t) (n : Nat) (v : View)
    (iter : core.ops.range.Range Std.Usize) (back : Slice Chunk → Slice Chunk)
    (pos dist r : Std.Usize) (l01 l02 l23 : Std.U16) (hv : WF v)
    (hn : iter.end.val - iter.start.val = n) (hend : iter.end.val = r.val + dist.val)
    (hd : 0 < dist.val) (hr : r.val ≤ iter.start.val)
    (hb : pos.val + r.val + 4 * dist.val ≤ v.shard_count.val) :
    ∃ v', engine.engine_scalar.Scalar.ifft_private_loop0_loop0_loop0 e iter back v.shard_count
        v.shard_chunk_count v.data pos dist l01 l02 l23 =
          .ok (v'.shard_count, v'.shard_chunk_count, v'.data, back) ∧ Upd v v' ∧
      ∀ k < lanes v, lawful.environment.model.transform.ifft_passes_loop0_loop0_loop0 QInst
        (els t v k) pos dist r l01 l02 l23 iter.start = .ok (els t v' k) := by
  have hmax := v.shard_count.hBounds
  obtain ⟨j, hj, hjv⟩ := add_ok r dist (by scalar_tac)
  induction n generalizing v iter with
  | zero =>
    refine ⟨v, ?_, Upd.refl v, fun k hk => ?_⟩
    · unfold engine.engine_scalar.Scalar.ifft_private_loop0_loop0_loop0
      rw [range_next_none iter (by omega)]
      simp only [Std.bind_ok, uncurry_apply_pair]
    · unfold lawful.environment.model.transform.ifft_passes_loop0_loop0_loop0
      rw [hj]
      simp only [Std.bind_ok]
      rw [ite_eq_right (ult_not iter.start j (by omega))]
  | succ n ih =>
    obtain ⟨s, hs, hnext⟩ := range_next_some iter (by omega)
    obtain ⟨p, hp, hpv⟩ := add_ok pos iter.start (by scalar_tac)
    obtain ⟨v1, bk, e1, u1, b1, m1⟩ := ifft_quad_ok e t he v p dist l01 l23 l02 hv hd (by omega)
    obtain ⟨v2, e2, u2, m2⟩ := ih v1 { start := s, «end» := iter.end } (u1.wf hv)
      (by dsimp only; omega) hend (by dsimp only; omega) (by rw [u1.1]; exact hb)
      (by rw [u1.1]; exact hmax)
    refine ⟨v2, ?_, u1.trans u2, fun k hk => ?_⟩
    · unfold engine.engine_scalar.Scalar.ifft_private_loop0_loop0_loop0
      rw [hnext]
      simp only [Std.bind_ok, uncurry_apply_pair, hp]
      rw [e1]
      simp only [Std.bind_ok, uncurry_apply_pair, b1.data]
      exact e2
    · unfold lawful.environment.model.transform.ifft_passes_loop0_loop0_loop0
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

theorem ifft_mid (e : Eng) (t : ExpLog) (he : EngineOk e t) (n : Nat) (v : View)
    (back : Slice Chunk → Slice Chunk) (pos trunc delta dist dist4 r : Std.Usize) (S : Nat)
    (hv : WF v) (hn : trunc.val - r.val ≤ n) (hd : 0 < dist.val) (h4 : dist4.val = 4 * dist.val)
    (hS : dist4.val ∣ S) (hr : dist4.val ∣ r.val) (ht : trunc.val ≤ S)
    (hlen : pos.val + S ≤ v.shard_count.val) (hdel : delta.val + S ≤ 65536) :
    ∃ v', engine.engine_scalar.Scalar.ifft_private_loop0_loop0 e back v.shard_count
        v.shard_chunk_count v.data pos trunc delta dist dist4 r =
          .ok (v'.shard_count, v'.shard_chunk_count, v'.data, back) ∧ Upd v v' ∧
      ∀ k < lanes v, lawful.environment.model.transform.ifft_passes_loop0_loop0 QInst
        (els t v k) e.skew pos trunc delta dist dist4 r = .ok (els t v' k) := by
  have hmax := max_ge
  induction n generalizing v r with
  | zero =>
    refine ⟨v, ?_, Upd.refl v, fun k hk => ?_⟩
    · unfold engine.engine_scalar.Scalar.ifft_private_loop0_loop0
      rw [ite_eq_right (ult_not r trunc (by omega))]
    · unfold lawful.environment.model.transform.ifft_passes_loop0_loop0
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
      obtain ⟨v1, e1, u1, m1⟩ := ifft_inner e t he _ v { start := r, «end» := i2 } (fun s => s)
        pos dist r e.skew.val[base.val]! e.skew.val[i4.val]! e.skew.val[i6.val]! hv rfl h2v hd
        (Nat.le_refl _) (by omega)
      obtain ⟨v2, e2, u2, m2⟩ := ih v1 r1 (u1.wf hv) (by omega)
        (by rw [h9v]; exact Nat.dvd_add hr (Nat.dvd_refl _)) (by rw [u1.1]; exact hlen)
      refine ⟨v2, ?_, u1.trans u2, fun k hk => ?_⟩
      · unfold engine.engine_scalar.Scalar.ifft_private_loop0_loop0
        rw [ite_eq_left (ult r trunc hlt)]
        simp only [Std.bind_ok, h2, h3, h5, h6, h7, h8, h9, g1, g2, g3, e1, uncurry_apply_pair]
        exact e2
      · unfold lawful.environment.model.transform.ifft_passes_loop0_loop0
        rw [ite_eq_left (ult r trunc hlt)]
        have m1' := m1 k hk
        simp only [Std.bind_ok, h2, h3, h5, h6, h7, h8, h9, g1, g2, g3, m1']
        exact m2 k (by rw [u1.lanes]; exact hk)
    · refine ⟨v, ?_, Upd.refl v, fun k hk => ?_⟩
      · unfold engine.engine_scalar.Scalar.ifft_private_loop0_loop0
        rw [ite_eq_right (ult_not r trunc hlt)]
      · unfold lawful.environment.model.transform.ifft_passes_loop0_loop0
        rw [ite_eq_right (ult_not r trunc hlt)]


theorem ifft_outer (e : Eng) (t : ExpLog) (he : EngineOk e t) (n : Nat) (v : View)
    (back : Slice Chunk → Slice Chunk) (pos size trunc delta dist dist4 : Std.Usize) (i j : Nat)
    (hv : WF v) (hn : j - i ≤ n) (hj : size.val = 2 ^ j) (hj16 : j ≤ 16) (hi : dist.val = 2 ^ i)
    (hij : i ≤ j) (h4 : dist4.val = 4 * dist.val) (ht : trunc.val ≤ size.val)
    (hlen : pos.val + size.val ≤ v.shard_count.val)
    (hdel : size.val = 1 ∨ delta.val + size.val ≤ 65536) :
    ∃ v' d m, engine.engine_scalar.Scalar.ifft_private_loop0 e back v.shard_count
        v.shard_chunk_count v.data pos size trunc delta dist dist4 =
          .ok (v'.shard_count, v'.shard_chunk_count, v'.data, d, back) ∧ Upd v v' ∧
      d.val = 2 ^ m ∧ m ≤ j ∧ j < m + 2 ∧
      ∀ k < lanes v, lawful.environment.model.transform.ifft_passes_loop0 QInst
        (els t v k) e.skew pos size trunc delta dist dist4 = .ok (d, els t v' k) := by
  have hp : (2 : Nat) ^ (i + 2) = 4 * 2 ^ i := by rw [Nat.pow_add]; omega
  have h16 : (2 : Nat) ^ j ≤ 65536 := Nat.pow_le_pow_right (by decide) hj16
  induction n generalizing v dist dist4 i with
  | zero =>
    have hge : ¬ dist4.val ≤ size.val := by
      have : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have : 0 < 2 ^ i := Nat.pow_pos (by decide)
      omega
    refine ⟨v, dist, i, ?_, Upd.refl v, hi, hij, by omega, fun k hk => ?_⟩
    · unfold engine.engine_scalar.Scalar.ifft_private_loop0
      rw [ite_eq_right (ule_not dist4 size hge)]
    · unfold lawful.environment.model.transform.ifft_passes_loop0
      rw [ite_eq_right (ule_not dist4 size hge)]
  | succ n ih =>
    by_cases hle : dist4.val ≤ size.val
    · have hij2 : i + 2 ≤ j := by
        apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
        omega
      have hS : dist4.val ∣ size.val := by
        rw [h4, hi, ← hp, hj]
        exact Nat.pow_dvd_pow 2 hij2
      have h0 : 0 < dist.val := by
        rw [hi]
        exact Nat.pow_pos (by decide)
      obtain ⟨v1, e1, u1, m1⟩ := ifft_mid e t he _ v (fun s => s) pos trunc delta dist dist4
        0#usize size.val hv (Nat.le_refl _) h0 h4 hS (Nat.dvd_zero _) ht hlen (by omega)
      obtain ⟨d1, h1, h1v⟩ := shl2_ok dist4 (by omega)
      obtain ⟨v2, d, m, e2, u2, hd, hm1, hm2, m2⟩ := ih v1 dist4 d1 (i + 2) (u1.wf hv) (by omega)
        (by omega) hij2 h1v (by rw [u1.1]; exact hlen) (by rw [Nat.pow_add]; omega)
      refine ⟨v2, d, m, ?_, u1.trans u2, hd, hm1, hm2, fun k hk => ?_⟩
      · unfold engine.engine_scalar.Scalar.ifft_private_loop0
        rw [ite_eq_left (ule dist4 size hle)]
        simp only [Std.bind_ok, e1, h1, uncurry_apply_pair]
        exact e2
      · unfold lawful.environment.model.transform.ifft_passes_loop0
        rw [ite_eq_left (ule dist4 size hle)]
        have m1' := m1 k hk
        simp only [Std.bind_ok, m1', h1]
        exact m2 k (by rw [u1.lanes]; exact hk)
    · have hji : j < i + 2 := by
        apply (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp
        omega
      refine ⟨v, dist, i, ?_, Upd.refl v, hi, hij, hji, fun k hk => ?_⟩
      · unfold engine.engine_scalar.Scalar.ifft_private_loop0
        rw [ite_eq_right (ule_not dist4 size hle)]
      · unfold lawful.environment.model.transform.ifft_passes_loop0
        rw [ite_eq_right (ule_not dist4 size hle)]

/-! ## The last layer, on a split view -/

/-- The view `v` is the views `a` and `b` one after the other. -/
structure Join (v a b : View) : Prop where
  data : v.data.val = a.data.val ++ b.data.val
  count : v.shard_count.val = a.shard_count.val + b.shard_count.val
  wa : a.shard_chunk_count = v.shard_chunk_count
  wb : b.shard_chunk_count = v.shard_chunk_count
  ha : WF a
  hb : WF b

theorem Join.wf {v a b : View} (h : Join v a b) : WF v := by
  have h1 := h.ha
  have h2 := h.hb
  unfold WF at *
  rw [h.data, List.length_append, h1, h2, h.wa, h.wb, h.count, Nat.add_mul]

theorem Join.lanes_a {v a b : View} (h : Join v a b) : lanes a = lanes v := by
  unfold lanes
  rw [h.wa]

theorem Join.lanes_b {v a b : View} (h : Join v a b) : lanes b = lanes v := by
  unfold lanes
  rw [h.wb]

theorem Join.laneV {v a b : View} (h : Join v a b) (k : Nat) (hk : k < lanes v) (i : Nat) :
    production.laneV v k i = if i < a.shard_count.val then production.laneV a k i
      else production.laneV b k (i - a.shard_count.val) := by
  have hkw := div_lt_lanes hk
  have la : a.data.val.length = a.shard_count.val * v.shard_chunk_count.val := by
    rw [← h.wa]
    exact h.ha
  unfold production.laneV laneAt
  rw [h.data, get_append, la, h.wa, h.wb]
  by_cases hi : i < a.shard_count.val
  · have := shard_end i _ v.shard_chunk_count.val hi
    rw [ite_eq_left hi, ite_eq_left (by omega)]
  · have := Nat.mul_le_mul_right v.shard_chunk_count.val (Nat.le_of_not_lt hi)
    rw [ite_eq_right hi, ite_eq_right (by omega), Nat.sub_mul]
    congr 2
    omega

/-- `split_at_mut` gives two views that join to `v`, and its backward function joins what they
become. -/
theorem split_ok' (v : View) (mid : Std.Usize) (hv : WF v) (hm : mid.val ≤ v.shard_count.val) :
    ∃ a b back back1, engine.shards.ShardsRefMut.split_at_mut v mid =
        .ok ((a, b), back, back1) ∧ Join v a b ∧ a.shard_count.val = mid.val ∧
      (∀ a' b', Upd a a' → Upd b b' →
        ∃ v', back ({ a with data := a'.data }, { b with data := b'.data }) = v' ∧ Upd v v' ∧
          Join v' a' b') ∧ Back v back1 := by
  have hd := v.data.property
  have hle := Nat.mul_le_mul_right v.shard_chunk_count.val hm
  rw [← hv] at hle
  obtain ⟨i, h1, h1v⟩ := mul_ok mid v.shard_chunk_count (by omega)
  obtain ⟨da, db, bk, e1, va, vb, hbk⟩ := split_at_mut_ok v.data i (by omega)
  have la : da.val.length = mid.val * v.shard_chunk_count.val := by
    rw [va, List.length_take]
    omega
  obtain ⟨i1, h2, h2v⟩ := sub_ok v.shard_count mid hm
  have lb : db.val.length = i1.val * v.shard_chunk_count.val := by
    rw [vb, List.length_drop, h2v, Nat.sub_mul, hv, h1v]
  obtain ⟨⟨a, ba⟩, e2, q2⟩ := exists_of_spec (new.lanes mid v.shard_chunk_count da la)
  obtain ⟨q2, wa, ba'⟩ := q2
  obtain ⟨⟨b, bb⟩, e3, q3⟩ := exists_of_spec (new.lanes i1 v.shard_chunk_count db lb)
  obtain ⟨q3, wb, bb'⟩ := q3
  subst q2 q3
  unfold engine.shards.ShardsRefMut.split_at_mut
  rw [massert_ok _ (ule mid v.shard_count hm)]
  simp only [Std.bind_ok, h1]
  rw [e1]
  simp only [Std.bind_ok, uncurry_apply_pair, e2, h2, e3]
  refine ⟨_, _, _, _, rfl, ⟨by rw [va, vb, List.take_append_drop], by
    show _ = mid.val + i1.val
    omega, rfl, rfl, wa, wb⟩, rfl, ?_, fun _ => rfl⟩
  intro a' b' ua ub
  have r1 := ba' { shard_count := mid, shard_chunk_count := v.shard_chunk_count, data := a'.data }
    ua.2.2
  have r2 := bb' { shard_count := i1, shard_chunk_count := v.shard_chunk_count, data := b'.data }
    ub.2.2
  have r3 := hbk a'.data b'.data (by rw [ua.2.2]; show da.val.length = _; rw [la, h1v])
    (by rw [ub.2.2]; show db.val.length = _; rw [vb, List.length_drop])
  refine ⟨{ v with data := bk (a'.data, b'.data) }, ?_, ⟨rfl, rfl, ?_⟩, ⟨r3, ?_, ua.2.1, ub.2.1,
    ua.wf wa, ub.wf wb⟩⟩
  · dsimp only
    rw [r1, r2]
  · dsimp only
    rw [r3, List.length_append, ua.2.2, ub.2.2]
    show da.val.length + db.val.length = _
    rw [va, vb, ← List.length_append, List.take_append_drop]
  · show v.shard_count.val = _
    rw [ua.1, ub.1]
    show _ = mid.val + i1.val
    omega

theorem ifft_last_loop (e : Eng) (t : ExpLog) (he : EngineOk e t) (n : Nat) (v a b : View)
    (iter : core.ops.range.Range Std.Usize) (back back1 : View → Slice Chunk)
    (pos dist : Std.Usize) (l : Std.U16) (hl : l ≠ engine.GF_MODULUS) (hJ : Join v a b)
    (hn : iter.end.val - iter.start.val = n) (hend : iter.end.val = dist.val)
    (ha : a.shard_count.val = pos.val + dist.val) (hb : dist.val ≤ b.shard_count.val) :
    ∃ a' b', engine.engine_scalar.Scalar.ifft_private_loop1 e iter back back1 pos l a b =
        .ok (a'.data, b'.data, fun s => back { a with data := s },
          fun s => back1 { b with data := s }) ∧ Upd a a' ∧ Upd b b' ∧
      ∀ v', Upd v v' → Join v' a' b' → ∀ k < lanes v,
        lawful.environment.model.transform.ifft_last_layer_loop BInst (els t v k) pos dist l
          iter.start = .ok (els t v' k) := by
  have hc := v.shard_count.hBounds
  have hjc := hJ.count
  induction n generalizing v a b iter back back1 with
  | zero =>
    refine ⟨a, b, ?_, Upd.refl a, Upd.refl b, fun v' uv hJ' k hk => ?_⟩
    · unfold engine.engine_scalar.Scalar.ifft_private_loop1
      rw [range_next_none iter (by omega)]
      simp only [Std.bind_ok, uncurry_apply_pair]
    · unfold lawful.environment.model.transform.ifft_last_layer_loop
      rw [ite_eq_right (ult_not iter.start dist (by omega))]
      have : v' = v := by
        rw [← uv.eq]
        have : v'.data = v.data := Slice.ext _ _ (by rw [hJ'.data, hJ.data])
        rw [this]
      rw [this]
  | succ n ih =>
    obtain ⟨s, hs, hnext⟩ := range_next_some iter (by omega)
    obtain ⟨x, h1, h1v⟩ := add_ok pos iter.start (by scalar_tac)
    obtain ⟨y, h2, h2v⟩ := add_ok x dist (by scalar_tac)
    obtain ⟨s0, bk0, bk0', e0, i0, p0, q0⟩ := index_mut_ok a x hJ.ha (by omega)
    obtain ⟨s1, bk1, bk1', e1, i1, p1, q1⟩ := index_mut_ok b iter.start hJ.hb (by omega)
    obtain ⟨a0, b0, f, la, lb, r⟩ := pibf_ok e t he s0 s1 l v.shard_chunk_count.val
      (by rw [i0.1, hJ.wa]) (by rw [i1.1, hJ.wb])
    have ua : Upd a (put a x.val a0) := put_upd _ _ _
    have ub : Upd b (put b iter.start.val b0) := put_upd _ _ _
    -- the joined view after this butterfly
    obtain ⟨v1, uv1, hJ1⟩ : ∃ v1, Upd v v1 ∧ Join v1 (put a x.val a0) (put b iter.start.val b0) := by
      have hlen : ((put a x.val a0).data.val ++ (put b iter.start.val b0).data.val).length =
          v.data.val.length := by
        rw [List.length_append, ua.2.2, ub.2.2, hJ.data, List.length_append]
      refine ⟨{ v with data := .from _ (by rw [hlen]; exact v.data.property) }, ⟨rfl, rfl, ?_⟩,
        ⟨?_, hJ.count, hJ.wa, hJ.wb, ua.wf hJ.ha, ub.wf hJ.hb⟩⟩
      · dsimp only
        rw [Slice.from_val, hlen]
      · dsimp only
        rw [Slice.from_val]
    obtain ⟨a', b', e2, u2, u3, m2⟩ := ih v1 (put a x.val a0) (put b iter.start.val b0)
      { start := s, «end» := iter.end } (fun srm => back { a with data := srm.data })
      (fun srm => back1 { b with data := srm.data }) hJ1
      (by dsimp only; omega) hend ha hb (by rw [uv1.1]; exact hc) hJ1.count
    refine ⟨a', b', ?_, ua.trans u2, ub.trans u3, fun v' uv hJ' k hk => ?_⟩
    · unfold engine.engine_scalar.Scalar.ifft_private_loop1
      rw [hnext]
      have f' : engine.engine_scalar.Scalar.ifft_butterfly_partial e s0 s1 l = .ok (a0, b0) := by
        unfold pibf at f
        rwa [ite_eq_right hl] at f
      have e0' : engine.shards.ShardsRefMut.Insts.CoreOpsIndexIndexMutUsizeSliceArrayU864.index_mut
        a x = .ok (s0, bk0, bk0') := e0
      have e1' : engine.shards.ShardsRefMut.Insts.CoreOpsIndexIndexMutUsizeSliceArrayU864.index_mut
        b iter.start = .ok (s1, bk1, bk1') := e1
      simp only [Std.bind_ok, uncurry_apply_pair, h1, e0', e1', f', q0.data, q1.data, p0, p1]
      exact e2
    · unfold lawful.environment.model.transform.ifft_last_layer_loop
      rw [ite_eq_left (ult iter.start dist (by omega))]
      obtain ⟨s', hs', hsv'⟩ := add_ok iter.start 1#usize (by scalar_tac)
      have : s' = s := UScalar.eq_of_val_eq (by rw [hsv', hs]; rfl)
      subst this
      have hka : k < lanes a := by rw [hJ.lanes_a]; exact hk
      have hkb : k < lanes b := by rw [hJ.lanes_b]; exact hk
      have hk1 : k < lanes v1 := by rw [uv1.lanes]; exact hk
      have m1 : mibf (els t v k) x y l = .ok (els t v1 k) := by
        apply mibf_ok t v v1 k x y l (by omega) (by omega) (by omega) uv1
        intro i hi
        obtain ⟨r1, r2⟩ := r k hk
        have gx : laneV v k x.val = elemAt s0.val k := by
          rw [hJ.laneV k hk, ite_eq_left (by omega), i0.elem k hka]
        have gy : laneV v k y.val = elemAt s1.val k := by
          rw [hJ.laneV k hk, ite_eq_right (by omega), i1.elem k hkb]
          congr 1
          omega
        rw [gx, gy, ← r1, ← r2, hJ1.laneV k hk1, hJ.laneV k hk]
        show (if i < a.shard_count.val then _ else laneV _ k (i - a.shard_count.val)) = _
        rw [laneV_put a x.val a0 hJ.ha (by omega) (by rw [la, hJ.wa]) k hka,
          laneV_put b iter.start.val b0 hJ.hb (by omega) (by rw [lb, hJ.wb]) k hkb]
        by_cases c1 : i < a.shard_count.val
        · rw [ite_eq_left c1, ite_eq_left c1, ite_eq_right (show ¬ i = y.val by omega)]
        · rw [ite_eq_right c1, ite_eq_right c1, ite_eq_right (show ¬ i = x.val by omega)]
          by_cases c2 : i = y.val
          · rw [ite_eq_left c2, ite_eq_left (by omega)]
          · rw [ite_eq_right c2, ite_eq_right (by omega)]
      unfold mibf at m1
      rw [ite_eq_right hl] at m1
      have m1' : lawful.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonLawfulEnvironmentModelTransformButterflies.ifft_butterfly
        (els t v k) x y l = .ok (els t v1 k) := m1
      simp only [Std.bind_ok, h1, h2, m1', hs']
      exact m2 v' (uv1.symm.trans uv) hJ' k hk1

/-- A view given by its fields, as production's loops return it. -/
abbrev viewOf (v : View) : View :=
  { shard_count := v.shard_count, shard_chunk_count := v.shard_chunk_count, data := v.data }

/-! ## The transform -/

theorem ifft_private_ok (e : Eng) (t : ExpLog) (he : EngineOk e t) (v : View)
    (pos size trunc delta : Std.Usize) (j : Nat) (hv : WF v) (hj16 : j ≤ 16)
    (hsize : size.val = 2 ^ j) (htr : trunc.val ≤ size.val)
    (hlen : pos.val + size.val ≤ v.shard_count.val)
    (hbound : size.val = 1 ∨ delta.val + size.val ≤ 65536) :
    ∃ v' back, engine.engine_scalar.Scalar.ifft_private e v pos size trunc delta =
        .ok (v', back) ∧ Upd v v' ∧ Back v back ∧ ∀ k < lanes v,
      lawful.environment.model.transform.ifft QInst XInst (els t v k) e.skew pos size trunc delta =
        .ok (els t v' k) := by
  have hmax := max_ge
  have hc := v.shard_count.hBounds
  obtain ⟨v1, d, m, e1, u1, hd, hm1, hm2, m1⟩ := ifft_outer e t he j v (fun s => s) pos size trunc
    delta 1#usize 4#usize 0 j hv (by omega) hsize hj16 rfl (Nat.zero_le _) rfl htr hlen hbound
  by_cases hlt : d.val < size.val
  · have hmj : j = m + 1 := by
      have : m < j := by
        apply (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp
        omega
      omega
    have h2d : size.val = 2 * d.val := by
      rw [hsize, hd, hmj, Nat.pow_succ]
      omega
    have hd0 : 0 < d.val := by
      rw [hd]
      exact Nat.pow_pos (by decide)
    have h16 : (2 : Nat) ^ j ≤ 65536 := Nat.pow_le_pow_right (by decide) hj16
    have hlen1 : pos.val + size.val ≤ v1.shard_count.val := by rw [u1.1]; exact hlen
    obtain ⟨i2, h2, h2v⟩ := add_ok d delta (by omega)
    obtain ⟨i3, h3, h3v⟩ := sub_ok i2 1#usize (by show 1 ≤ i2.val; omega)
    have h3v' : i3.val = i2.val - 1 := h3v
    have g1 := skew_ok e.skew i3 (by omega)
    obtain ⟨i4, h4, h4v⟩ := add_ok pos d (by scalar_tac)
    generalize e.skew.val[i3.val]! = l at g1
    by_cases hl : l = engine.GF_MODULUS
    · obtain ⟨v2, bk, e2, u2, b2, m2⟩ := xor_within_ok v1 i4 pos d (u1.wf hv) (by omega) (by omega)
        (Or.inr (by omega))
      refine ⟨v2, fun u => { v with data := u.data }, ?_, u1.trans u2, fun _ => rfl,
        fun k hk => ?_⟩
      · unfold engine.engine_scalar.Scalar.ifft_private
        simp only [Std.bind_ok, e1, uncurry_apply_pair]
        rw [ite_eq_left (ult d size hlt)]
        simp only [Std.bind_ok, h2, h3, g1]
        rw [ite_eq_left hl]
        simp only [Std.bind_ok, h4]
        have e2' : engine.utils.xor_within (viewOf v1) i4 pos d = _ := e2
        rw [e2']
        simp only [Std.bind_ok, uncurry_apply_pair, b2.data]
      · unfold lawful.environment.model.transform.ifft lawful.environment.model.transform.ifft_passes
        have m1' := m1 k hk
        simp only [Std.bind_ok, m1', uncurry_apply_pair]
        rw [ite_eq_left (ult d size hlt)]
        unfold lawful.environment.model.transform.ifft_last_layer
        simp only [Std.bind_ok, h2, h3, g1]
        rw [ite_eq_left hl]
        simp only [Std.bind_ok, h4]
        exact m2 t k (by rw [u1.lanes]; exact hk)
    · obtain ⟨a, b, bk, bk1, e2, hJ, ca, hbk, hbk1⟩ := split_ok' v1 i4 (u1.wf hv) (by omega)
      have hjc := hJ.count
      obtain ⟨a', b', e3, ua, ub, m2⟩ := ifft_last_loop e t he _ v1 a b
        { start := 0#usize, «end» := d } (fun srm => srm.data) (fun srm => srm.data) pos d l hl hJ
        rfl rfl (by omega) (by omega)
      obtain ⟨v2, e4, u2, hJ2⟩ := hbk a' b' ua ub
      refine ⟨v2, fun u => { v with data := u.data }, ?_, u1.trans u2, fun _ => rfl,
        fun k hk => ?_⟩
      · unfold engine.engine_scalar.Scalar.ifft_private
        simp only [Std.bind_ok, e1, uncurry_apply_pair]
        rw [ite_eq_left (ult d size hlt)]
        simp only [Std.bind_ok, h2, h3, g1]
        rw [ite_eq_right hl]
        simp only [Std.bind_ok, h4]
        have e2' : engine.shards.ShardsRefMut.split_at_mut (viewOf v1) i4 = _ := e2
        rw [e2']
        simp only [Std.bind_ok, uncurry_apply_pair]
        rw [e3]
        simp only [Std.bind_ok, uncurry_apply_pair, hbk1.data]
        rw [e4]
      · unfold lawful.environment.model.transform.ifft lawful.environment.model.transform.ifft_passes
        have m1' := m1 k hk
        simp only [Std.bind_ok, m1', uncurry_apply_pair]
        rw [ite_eq_left (ult d size hlt)]
        unfold lawful.environment.model.transform.ifft_last_layer
        simp only [Std.bind_ok, h2, h3, g1]
        rw [ite_eq_right hl]
        exact m2 v2 u2 hJ2 k (by rw [u1.lanes]; exact hk)
  · refine ⟨v1, fun u => { v with data := u.data }, ?_, u1, fun _ => rfl, fun k hk => ?_⟩
    · unfold engine.engine_scalar.Scalar.ifft_private
      simp only [Std.bind_ok, e1, uncurry_apply_pair]
      rw [ite_eq_right (ult_not d size hlt)]
    · unfold lawful.environment.model.transform.ifft lawful.environment.model.transform.ifft_passes
      have m1' := m1 k hk
      simp only [Std.bind_ok, m1', uncurry_apply_pair]
      rw [ite_eq_right (ult_not d size hlt)]

/-- `Scalar::ifft` is the model's `ifft` on every lane. -/
theorem ifft.lanes (e : Eng) (t : ExpLog) (he : EngineOk e t) (v : View)
    (pos size trunc delta : Std.Usize) (k : Nat) (hv : WF v) (hk : k ≤ 16)
    (hsize : size.val = 2 ^ k) (htr : trunc.val ≤ size.val)
    (hlen : pos.val + size.val ≤ v.shard_count.val)
    (hbound : size.val = 1 ∨ delta.val + size.val ≤ 65536) :
    SInst.ifft e v pos size trunc delta ⦃ v' back => Upd v v' ∧ Back v back ∧
      Refines t e.skew v v' (fun x => WInst.ifft x pos size trunc delta) ⦄ := by
  show engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.ifft
    e v pos size trunc delta ⦃ _ ⦄
  unfold engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.ifft
  obtain ⟨v', back, e1, u, hb, m⟩ := ifft_private_ok e t he v pos size trunc delta k hv hk hsize htr
    hlen hbound
  rw [validate_ok v pos size trunc delta k hk hsize htr hlen hbound]
  simp only [Std.bind_ok, e1, uncurry_apply_pair, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨u, fun x => ?_, fun i hi => ?_⟩
  · simp only [hb.data]
  · show lawful.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonLawfulEnvironmentModelScheduleWork.ifft
      (work t e.skew v i) pos size trunc delta = _
    unfold lawful.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonLawfulEnvironmentModelScheduleWork.ifft
    have := m i hi
    simp only [work, this, Std.bind_ok]

/-- `utils::ifft_skew_end`: `ifft` with `delta = pos + size`. The model computes the same sum. -/
theorem ifft_skew_end.lanes (e : Eng) (t : ExpLog) (he : EngineOk e t) (v : View)
    (pos size trunc : Std.Usize) (k : Nat) (hv : WF v) (hk : k ≤ 16)
    (hsize : size.val = 2 ^ k) (htr : trunc.val ≤ size.val)
    (hlen : pos.val + size.val ≤ v.shard_count.val)
    (hbound : size.val = 1 ∨ pos.val + size.val + size.val ≤ 65536) :
    engine.utils.ifft_skew_end SInst e v pos size trunc ⦃ v' back => Upd v v' ∧ Back v back ∧
      Refines t e.skew v v' (fun x => do let d ← pos + size; WInst.ifft x pos size trunc d) ⦄ := by
  have hc := v.shard_count.hBounds
  obtain ⟨d, h1, h1v⟩ := add_ok pos size (by scalar_tac)
  obtain ⟨⟨v', back⟩, e1, h2⟩ := exists_of_spec (ifft.lanes e t he v pos size trunc d k hv hk hsize
    htr hlen (by omega))
  obtain ⟨u, hb, m⟩ := h2
  unfold engine.utils.ifft_skew_end
  simp only [Std.bind_ok, h1]
  have e1' : engine.engine_scalar.Scalar.Insts.Commonware_cryptographyReed_solomonEngineEngine.ifft
    e v pos size trunc d = .ok (v', back) := e1
  rw [e1']
  simp only [Std.bind_ok, uncurry_apply_pair, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨u, fun x => ?_, fun i hi => ?_⟩
  · simp only [hb.data]
  · exact m i hi

end
end
end commonware_cryptography.reed_solomon.production
