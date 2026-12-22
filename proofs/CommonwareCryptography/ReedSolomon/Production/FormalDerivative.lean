module
public import CommonwareCryptography.ReedSolomon.Production.Butterflies
public import CommonwareCryptography.ReedSolomon.Derivative

/-! # `utils::formal_derivative`

Production runs the passes of the formal derivative in blocks of four shards, whose leaf combines
the last passes of the block, and then the remaining passes. On every lane this is the model's
`formal_derivative` from the first pass: `formal_derivative.lanes`. Checked; nothing here is
trusted. -/

namespace commonware_cryptography.reed_solomon.production
open Aeneas Aeneas.Std LawfulCheck commonware_cryptography.reed_solomon.reference
@[expose] public section
noncomputable section

/-! ## One pass -/

/-- `trailing_zeros` of a number is the exponent of its lowest set bit. -/
theorem trailing_zeros_ok (x : Std.Usize) (t q : Nat) (h : x.val = 2 ^ t * (2 * q + 1)) :
    ∃ z : Std.U32, core.num.Usize.trailing_zeros x = .ok z ∧ z.val = t := by
  have hnb := numBits_ge
  have hnb' : UScalarTy.Usize.numBits ≤ 64 := by
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> omega
  have hx := x.hBounds
  have hpos : 2 ^ t ≤ x.val := by
    rw [h]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have ht : t < UScalarTy.Usize.numBits :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (by omega)
  have hf : (List.range UScalarTy.Usize.numBits).find? (fun i => x.val.testBit i) = some t := by
    rw [List.find?_range_eq_some]
    refine ⟨?_, List.mem_range.mpr ht, fun j hj => ?_⟩
    · rw [h, Nat.testBit_two_pow_mul]
      simp
    · rw [h, Nat.testBit_two_pow_mul]
      simp [show ¬ t ≤ j by omega]
  unfold core.num.Usize.trailing_zeros
  simp only [hf, Option.getD_some]
  unfold UScalar.tryMk UScalar.tryMkOpt
  have hc : UScalar.check_bounds .U32 t := by
    simp only [UScalar.check_bounds, UScalarTy.numBits]
    have : t < 4294967296 := by omega
    simpa using this
  rw [dite_eq_left hc]
  exact ⟨_, rfl, by simp⟩

theorem shl_one_ok (z : Std.U32) (t : Nat) (hz : z.val = t) (x : Std.Usize) (h : 2 ^ t ≤ x.val) :
    ∃ y : Std.Usize, (1#usize <<< z : RustM Std.Usize) = .ok y ∧ y.val = 2 ^ t := by
  have hx := x.hBounds
  have ht : t < UScalarTy.Usize.numBits :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (by omega)
  have h' : (1#usize <<< z : RustM Std.Usize) ⦃ y => y.val = 1 <<< z.val % Usize.size ⦄ := by
    step as ⟨y, hy⟩
    exact hy
  obtain ⟨y, h1, h2⟩ := exists_of_spec h'
  refine ⟨y, h1, ?_⟩
  have hxs : x.val < Usize.size := by scalar_tac
  have hs : 2 ^ t < Usize.size := by omega
  rw [h2, hz, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hs]

theorem shard_count_els (t : ExpLog) (v : View) (k : Nat) :
    formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformShardXor.shard_count
      (els t v k) = .ok v.shard_count := by
  unfold formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformShardXor.shard_count
  have : alloc.vec.Vec.len (els t v k).data = v.shard_count := by
    apply UScalar.eq_of_val_eq
    have := lane_length v k
    simpa [els] using this
  rw [this]

theorem pass_ok (v : View) (i : Std.Usize) (hv : WF v) (h0 : 0 < i.val)
    (hi : i.val < v.shard_count.val) :
    ∃ tz width rest x v' bk, core.num.Usize.trailing_zeros i = .ok tz ∧
      (1#usize <<< tz : RustM Std.Usize) = .ok width ∧
      (v.shard_count - i : RustM Std.Usize) = .ok rest ∧
      (i - width : RustM Std.Usize) = .ok x ∧
      engine.utils.xor_within v x i (core.cmp.impls.OrdUsize.min width rest) = .ok (v', bk) ∧
      Upd v v' ∧ Back v bk ∧ ∀ (t : ExpLog), ∀ k < lanes v,
        formal.environment.model.transform.derivative_pass XInst (els t v k) i =
          .ok (els t v' k) := by
  obtain ⟨t, q, htq⟩ := derivative.exists_odd_part i.val (by omega)
  have hle : 2 ^ t ≤ i.val := by
    rw [htq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨tz, h1, h1v⟩ := trailing_zeros_ok i t q htq
  obtain ⟨width, h2, h2v⟩ := shl_one_ok tz t h1v i hle
  obtain ⟨rest, h3, h3v⟩ := sub_ok v.shard_count i (by omega)
  obtain ⟨x, h4, h4v⟩ := sub_ok i width (by omega)
  have hm := core.cmp.impls.OrdUsize.min_val width rest
  have hm1 : (core.cmp.impls.OrdUsize.min width rest).val ≤ width.val := by omega
  have hm2 : (core.cmp.impls.OrdUsize.min width rest).val ≤ rest.val := by omega
  obtain ⟨v', bk, e, u, b, m⟩ := xor_within_ok v x i (core.cmp.impls.OrdUsize.min width rest) hv
    (by omega) (by omega) (Or.inl (by omega))
  refine ⟨tz, width, rest, x, v', bk, h1, h2, h3, h4, e, u, b, fun t' k hk => ?_⟩
  unfold formal.environment.model.transform.derivative_pass
  obtain ⟨i1, g1, g1v⟩ := sub_ok i 1#usize (by show 1 ≤ i.val; omega)
  have g1v' : i1.val = i.val - 1 := g1v
  have hw : i &&& ~~~i1 = width := by
    apply UScalar.eq_of_val_eq
    have hnot : (~~~i1).val = 2 ^ System.Platform.numBits - 1 - i1.val := by
      show (~~~i1.bv).toNat = _
      rw [BitVec.toNat_not]
      rfl
    rw [UScalar.val_and, hnot, g1v', h2v]
    exact derivative.lowest_bit _ i.val t q i.bv.isLt htq
  have hs := shard_count_els t' v k
  simp only [g1, Std.bind_ok, lift, hw, hs, h3]
  have hcount : (if width < rest then (.ok width : RustM Std.Usize) else .ok rest) =
      .ok (core.cmp.impls.OrdUsize.min width rest) := by
    have : core.cmp.impls.OrdUsize.min width rest = if width < rest then width else rest := by
      apply UScalar.eq_of_val_eq
      by_cases hc : width.val < rest.val
      · rw [ite_eq_left (show width < rest from hc)]
        omega
      · rw [ite_eq_right (show ¬ width < rest from hc)]
        omega
    rw [this]
    split <;> rfl
  rw [hcount]
  simp only [Std.bind_ok, h4]
  exact m t' k hk

/-! ## The leaf -/

theorem arr_index_ok (c : Chunk) (i : Std.Usize) (h : i.val < 64) :
    Array.index_usize c i = .ok c.val[i.val]! := by
  have hl : c.val.length = 64 := by simp
  apply ok_of_spec
  apply WP.spec_mono (Array.index_usize_spec c i (by show _ < c.val.length; omega))
  intro x hx
  rw [hx, getElem!_pos c.val i.val (by omega)]

theorem arr_update_ok (c : Chunk) (i : Std.Usize) (x : Std.U8) (h : i.val < 64) :
    Array.update c i x = .ok (c.set i x) := by
  have hl : c.val.length = 64 := by simp
  exact ok_of_spec (Array.update_spec c i x (by show _ < c.val.length; omega))

theorem arr_set_get (c : Chunk) (i : Std.Usize) (x : Std.U8) (j : Nat) (hi : i.val < 64) :
    (c.set i x).val[j]! = if j = i.val then x else c.val[j]! := by
  have hlen : c.val.length = 64 := by simp
  by_cases h : j = i.val
  · subst h; simp [hi, hlen]
  · simp [h]

theorem leaf_bytes (n : Nat) (iter : core.ops.range.Range Std.Usize) (a b c d : Chunk)
    (hn : 64 - iter.start.val = n) (he : iter.end.val = 64) :
    ∃ a' b' c', engine.utils.formal_derivative_loop0_loop0_loop0 iter a b c d = .ok (a', b', c') ∧
      ∀ j < 64,
        (a'.val[j]! = if iter.start.val ≤ j then a.val[j]! ^^^ (b.val[j]! ^^^ c.val[j]!)
          else a.val[j]!) ∧
        (b'.val[j]! = if iter.start.val ≤ j then b.val[j]! ^^^ d.val[j]! else b.val[j]!) ∧
        (c'.val[j]! = if iter.start.val ≤ j then c.val[j]! ^^^ d.val[j]! else c.val[j]!) := by
  induction n generalizing iter a b c with
  | zero =>
    unfold engine.utils.formal_derivative_loop0_loop0_loop0
    rw [range_next_none iter (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
    refine ⟨a, b, c, rfl, fun j hj => ?_⟩
    simp only [show ¬ iter.start.val ≤ j by omega, ite_false, and_self]
  | succ n ih =>
    unfold engine.utils.formal_derivative_loop0_loop0_loop0
    obtain ⟨s, hs, hnext⟩ := range_next_some iter (by omega)
    have hi : iter.start.val < 64 := by omega
    rw [hnext]
    simp only [Std.bind_ok, uncurry_apply_pair, lift, arr_index_ok _ _ hi, arr_update_ok _ _ _ hi]
    obtain ⟨a', b', c', e, hv⟩ := ih { start := s, «end» := iter.end }
      (a.set iter.start (a.val[iter.start.val]! ^^^ (b.val[iter.start.val]! ^^^
        c.val[iter.start.val]!)))
      (b.set iter.start (b.val[iter.start.val]! ^^^ d.val[iter.start.val]!))
      (c.set iter.start (c.val[iter.start.val]! ^^^ d.val[iter.start.val]!))
      (by dsimp only; omega) he
    refine ⟨a', b', c', e, fun j hj => ?_⟩
    have h := hv j hj
    simp only [arr_set_get _ _ _ _ hi] at h
    by_cases h1 : j = iter.start.val
    · subst h1
      simp only [show ¬ s.val ≤ iter.start.val by omega, ite_true, ite_false] at h
      simp only [Nat.le_refl, ite_true]
      exact h
    · by_cases h2 : s.val ≤ j
      · simp only [h1, h2, ite_true, ite_false] at h
        simp only [show iter.start.val ≤ j by omega, ite_true]
        exact h
      · simp only [h1, h2, ite_false] at h
        simp only [show ¬ iter.start.val ≤ j by omega, ite_false]
        exact h

theorem eq_xorChunk (c a b : Chunk) (h : ∀ j < 64, c.val[j]! = a.val[j]! ^^^ b.val[j]!) :
    c = xorChunk a b := by
  apply Aeneas.Std.Array.ext
  apply list_ext! _ _ (by simp)
  intro q hq
  have : q < 64 := by simpa using hq
  rw [h q this, xorChunk_get _ _ _ this]

theorem leaf_chunks (n : Nat) (ia ib ic id : core.slice.iter.IterMut Chunk)
    (ba bb bc bd : core.slice.iter.IterMut Chunk → core.slice.iter.IterMut Chunk)
    (hn : ia.slice.val.length - ia.i = n) (hb : ib.slice.val.length = ia.slice.val.length)
    (hc : ic.slice.val.length = ia.slice.val.length)
    (hd : id.slice.val.length = ia.slice.val.length) (ib' : ib.i = ia.i) (ic' : ic.i = ia.i)
    (id' : id.i = ia.i) :
    ∃ ra rb rc rd, engine.utils.formal_derivative_loop0_loop0 ia ba bb bc bd ib ic id =
        .ok (ba ra, bb rb, bc rc, bd rd) ∧
      Rewrites (fun j => xorChunk ia.slice.val[j]! (xorChunk ib.slice.val[j]! ic.slice.val[j]!))
        ia.i ia.slice ra.slice ∧
      Rewrites (fun j => xorChunk ib.slice.val[j]! id.slice.val[j]!) ia.i ib.slice rb.slice ∧
      Rewrites (fun j => xorChunk ic.slice.val[j]! id.slice.val[j]!) ia.i ic.slice rc.slice ∧
      Rewrites (fun j => id.slice.val[j]!) ia.i id.slice rd.slice := by
  induction n generalizing ia ib ic id ba bb bc bd with
  | zero =>
    unfold engine.utils.formal_derivative_loop0_loop0
    rw [next_mut_none ia (by omega)]
    exact ⟨ia, ib, ic, id, by simp only [Std.bind_ok, uncurry_apply_pair],
      Rewrites.done _ _ _ (by omega), Rewrites.done _ _ _ (by omega),
      Rewrites.done _ _ _ (by omega), Rewrites.done _ _ _ (by omega)⟩
  | succ n ih =>
    unfold engine.utils.formal_derivative_loop0_loop0
    rw [next_mut_some ia (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [next_mut_some ib (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [next_mut_some ic (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [next_mut_some id (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair]
    obtain ⟨a', b', c', e, h⟩ := leaf_bytes 64
      { start := 0#usize, «end» := engine.SHARD_CHUNK_BYTES } ia.slice.val[ia.i]!
      ib.slice.val[ib.i]! ic.slice.val[ic.i]! id.slice.val[id.i]! rfl
      (by simp only [engine.SHARD_CHUNK_BYTES]; rfl)
    rw [e]
    simp only [Std.bind_ok, uncurry_apply_pair]
    have ha' : a' = xorChunk ia.slice.val[ia.i]!
        (xorChunk ib.slice.val[ib.i]! ic.slice.val[ic.i]!) := by
      apply eq_xorChunk
      intro j hj
      rw [xorChunk_get _ _ _ hj]
      exact ((h j hj).1).trans (ite_eq_left (Nat.zero_le j))
    have hb' : b' = xorChunk ib.slice.val[ib.i]! id.slice.val[id.i]! := by
      apply eq_xorChunk
      intro j hj
      exact ((h j hj).2.1).trans (ite_eq_left (Nat.zero_le j))
    have hc' : c' = xorChunk ic.slice.val[ic.i]! id.slice.val[id.i]! := by
      apply eq_xorChunk
      intro j hj
      exact ((h j hj).2.2).trans (ite_eq_left (Nat.zero_le j))
    obtain ⟨ra, rb, rc, rd, e1, q1, q2, q3, q4⟩ := ih { ia with i := ia.i + 1 }
      { ib with i := ib.i + 1 } { ic with i := ic.i + 1 } { id with i := id.i + 1 } _ _ _ _
      (by dsimp only; omega) hb hc hd (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
    rw [e1]
    refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_⟩
    · have := Rewrites.step _ _ _ _ (show ia.i < ia.slice.val.length by omega) q1
      rw [ha', ib', ic']
      exact this
    · have := Rewrites.step _ _ _ _ (show ia.i < ib.slice.val.length by omega) q2
      rw [hb', ib', id']
      exact this
    · have := Rewrites.step _ _ _ _ (show ia.i < ic.slice.val.length by omega) q3
      rw [hc', ic', id']
      exact this
    · have := Rewrites.step _ _ _ _ (show ia.i < id.slice.val.length by omega) q4
      rw [id']
      exact this

/-- The model's leaf on a lane. -/
theorem model_leaf (t : ExpLog) (v v' : View) (k : Nat) (p0 p1 p2 p3 : Std.Usize)
    (h1 : p1.val = p0.val + 1) (h2 : p2.val = p0.val + 2) (h3 : p3.val = p0.val + 3)
    (hi : p3.val < v.shard_count.val) (hu : Upd v v')
    (h : ∀ i < v.shard_count.val, laneV v' k i =
      if i = p3.val then laneV v k p3.val
      else if i = p2.val then laneV v k p2.val ^^^ laneV v k p3.val
      else if i = p1.val then laneV v k p1.val ^^^ laneV v k p3.val
      else if i = p0.val then laneV v k p0.val ^^^ (laneV v k p1.val ^^^ laneV v k p2.val)
      else laneV v k i) :
    formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformShardXor.xor_leaf
      (els t v k) p0 = .ok (els t v' k) := by
  have hc := v.shard_count.hBounds
  have hl := lane_length v k
  unfold formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformShardXor.xor_leaf
  obtain ⟨q1, g1, g1v⟩ := add_ok p0 1#usize (by show p0.val + 1 ≤ _; scalar_tac)
  obtain ⟨q2, g2, g2v⟩ := add_ok p0 2#usize (by show p0.val + 2 ≤ _; scalar_tac)
  obtain ⟨q3, g3, g3v⟩ := add_ok p0 3#usize (by show p0.val + 3 ≤ _; scalar_tac)
  have : q1 = p1 := UScalar.eq_of_val_eq (by rw [g1v, h1]; rfl)
  subst this
  have : q2 = p2 := UScalar.eq_of_val_eq (by rw [g2v, h2]; rfl)
  subst this
  have : q3 = p3 := UScalar.eq_of_val_eq (by rw [g3v, h3]; rfl)
  subst this
  simp only [Std.bind_ok, g1, g2, g3, els, lift]
  rw [vidx_ok _ q1 (by omega)]
  simp only [Std.bind_ok]
  rw [vidx_ok _ q2 (by omega)]
  simp only [Std.bind_ok]
  rw [vidx_ok _ q3 (by omega)]
  simp only [Std.bind_ok]
  rw [vmut_ok _ p0 (by omega)]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [vmut_ok _ q1 (by rw [vset_length]; omega)]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [vmut_ok _ q2 (by rw [vset_length, vset_length]; omega)]
  simp only [Std.bind_ok, uncurry_apply_pair]
  refine els_eq t v v' k _ hu (by rw [vset_length, vset_length, vset_length, hl]) (fun i hi' => ?_)
  rw [vset_get _ _ _ _ (by rw [vset_length, vset_length]; omega),
    vset_get _ _ _ _ (by rw [vset_length]; omega), vset_get _ _ _ _ (by omega), h i hi',
    lane_get _ _ _ hi', lane_get _ _ q1.val (by omega), lane_get _ _ q2.val (by omega),
    lane_get _ _ q3.val (by omega), lane_get _ _ p0.val (by omega)]
  by_cases c : i = q3.val
  · rw [ite_eq_left c, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), c]
  · rw [ite_eq_right c]

theorem elemAt_xor (s a b : Slice Chunk) (F : Nat → Chunk) (w k : Nat) (hk : k < 32 * w)
    (r : Rewrites F 0 s a) (hs : s.val.length = w) (x y : Chunk)
    (hF : F (k / 32) = xorChunk x y) :
    elemAt a.val k = elemU x (k % 32) ^^^ elemU y (k % 32) := by
  rw [rewrites_elemAt F s a r k (by omega), hF, xorChunk_elem _ _ _ (by omega)]

/-- One leaf of production: borrow four shards and combine them. -/
theorem leaf_ok (v : View) (base : Std.Usize) (hv : WF v)
    (hi : base.val + 4 ≤ v.shard_count.val) :
    ∃ a b c d bk bk1 ra rb rc rd v',
      engine.shards.ShardsRefMut.dist4_mut v base 1#usize = .ok ((a, b, c, d), bk, bk1) ∧
      engine.utils.formal_derivative_loop0_loop0 { slice := a } (fun im => im) (fun im => im)
        (fun im => im) (fun im => im) { slice := b } { slice := c } { slice := d } =
          .ok (ra, rb, rc, rd) ∧
      bk (ra.slice, rb.slice, rc.slice, rd.slice) = v' ∧ Upd v v' ∧ Back v bk1 ∧
      ∀ (t : ExpLog), ∀ k < lanes v,
        formal.environment.model.elements.Elements.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelTransformShardXor.xor_leaf
          (els t v k) base = .ok (els t v' k) := by
  have hc := v.shard_count.hBounds
  obtain ⟨a, b, c, d, bk, bk1, e, i0, i1, i2, i3, hb, hb1⟩ := dist4_ok v base 1#usize hv (by decide)
    (by show base.val + 3 * 1 < _; omega)
  obtain ⟨p1, -, g1⟩ := add_ok base 1#usize (by show base.val + 1 ≤ _; scalar_tac)
  obtain ⟨p2, -, g2⟩ := add_ok base 2#usize (by show base.val + 2 ≤ _; scalar_tac)
  obtain ⟨p3, -, g3⟩ := add_ok base 3#usize (by show base.val + 3 ≤ _; scalar_tac)
  have g1' : p1.val = base.val + 1 := g1
  have g2' : p2.val = base.val + 2 := g2
  have g3' : p3.val = base.val + 3 := g3
  have j1 : base.val + (1#usize).val = p1.val := g1.symm
  have j2 : base.val + 2 * (1#usize).val = p2.val := g2.symm
  have j3 : base.val + 3 * (1#usize).val = p3.val := g3.symm
  rw [j1] at i1 hb
  rw [j2] at i2 hb
  rw [j3] at i3 hb
  obtain ⟨ra, rb, rc, rd, f, q0, q1, q2, q3⟩ := leaf_chunks _ { slice := a } { slice := b }
    { slice := c } { slice := d } (fun im => im) (fun im => im) (fun im => im) (fun im => im) rfl
    (by show b.val.length = a.val.length; rw [i1.1, i0.1])
    (by show c.val.length = a.val.length; rw [i2.1, i0.1])
    (by show d.val.length = a.val.length; rw [i3.1, i0.1]) rfl rfl rfl
  have l0 : ra.slice.val.length = v.shard_chunk_count.val := q0.1.trans i0.1
  have l1 : rb.slice.val.length = v.shard_chunk_count.val := q1.1.trans i1.1
  have l2 : rc.slice.val.length = v.shard_chunk_count.val := q2.1.trans i2.1
  have l3 : rd.slice.val.length = v.shard_chunk_count.val := q3.1.trans i3.1
  refine ⟨a, b, c, d, bk, bk1, ra, rb, rc, rd,
    put4 v base.val p1.val p2.val p3.val ra.slice rb.slice rc.slice rd.slice, e, f,
    hb _ _ _ _ l0 l1 l2 l3, put4_upd _ _ _ _ _ _ _ _ _, hb1, fun t k hk => ?_⟩
  have hk' : k < 32 * v.shard_chunk_count.val := hk
  apply model_leaf t v _ k base p1 p2 p3 g1' g2' g3' (by omega) (put4_upd _ _ _ _ _ _ _ _ _)
  intro i _
  rw [laneV_put4 v _ _ _ _ _ _ _ _ hv (by omega) (by omega) (by omega) (by omega)
    ⟨l0, l1, l2, l3⟩ k hk i, ← i0.elem k hk, ← i1.elem k hk, ← i2.elem k hk, ← i3.elem k hk]
  rw [rewrites_elemAt _ _ _ q3 k (by show k < 32 * d.val.length; rw [i3.1]; exact hk'),
    rewrites_elemAt _ _ _ q2 k (by show k < 32 * c.val.length; rw [i2.1]; exact hk'),
    rewrites_elemAt _ _ _ q1 k (by show k < 32 * b.val.length; rw [i1.1]; exact hk'),
    rewrites_elemAt _ _ _ q0 k (by show k < 32 * a.val.length; rw [i0.1]; exact hk'),
    xorChunk_elem _ _ _ (by omega), xorChunk_elem _ _ _ (by omega), xorChunk_elem _ _ _ (by omega),
    xorChunk_elem _ _ _ (by omega)]
  rfl

/-! ## The loops -/

theorem step_next_some (it : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
    (h4 : it.step_by = 4#usize) (h : it.iter.start.val + 4 ≤ it.iter.end.val) :
    ∃ s : Std.Usize, s.val = it.iter.start.val + 4 ∧
      core.iter.adapters.step_by.IteratorStepBy.next
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) it =
        .ok (some it.iter.start,
          { iter := { start := s, «end» := it.iter.end }, step_by := it.step_by }) := by
  have hs : it.step_by.val = 4 := by rw [h4]; rfl
  obtain ⟨⟨o, it'⟩, he, h1, h2, h3, h5⟩ := exists_of_spec
    (core.iter.adapters.step_by.IteratorStepBy.next_Range_UScalar_some_spec
      (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
      (fun _ => rfl) (fun _ _ => rfl) it (by omega) (by omega) (by omega))
  refine ⟨it'.iter.start, by omega, ?_⟩
  rw [← h3, ← h5, ← h1]
  exact he

theorem step_next_none (it : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
    (h : it.iter.end.val ≤ it.iter.start.val) :
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) it = .ok (none, it) := by
  obtain ⟨⟨o, it'⟩, he, h1, h2⟩ := exists_of_spec
    (core.iter.adapters.step_by.IteratorStepBy.next_Range_UScalar_none_spec
      (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
      (fun _ _ => rfl) it h)
  subst h1 h2
  exact he

/-- A view given by its fields, as the loops pass it. -/
abbrev fields (v : View) : View :=
  { shard_count := v.shard_count, shard_chunk_count := v.shard_chunk_count, data := v.data }

theorem blocks_ok (n : Nat) (v : View)
    (it : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
    (back : Slice Chunk → Slice Chunk) (stop : Std.Usize) (hv : WF v) (h4 : it.step_by = 4#usize)
    (hend : it.iter.end = stop) (hn : stop.val - it.iter.start.val ≤ n)
    (hs : 4 ∣ stop.val) (hb : 4 ∣ it.iter.start.val) (hstop : stop.val ≤ v.shard_count.val) :
    ∃ v', engine.utils.formal_derivative_loop0 it back v.shard_count v.shard_chunk_count v.data =
        .ok (v'.shard_count, v'.shard_chunk_count, v'.data, back) ∧ Upd v v' ∧
      ∀ (t : ExpLog), ∀ k < lanes v,
        formal.environment.model.transform.derivative_blocks_loop XInst (els t v k) stop
          it.iter.start = .ok (els t v' k) := by
  have hmax := stop.hBounds
  subst hend
  induction n generalizing v it with
  | zero =>
    refine ⟨v, ?_, Upd.refl v, fun t k hk => ?_⟩
    · unfold engine.utils.formal_derivative_loop0
      rw [step_next_none it (by omega)]
      simp only [Std.bind_ok, uncurry_apply_pair]
    · unfold formal.environment.model.transform.derivative_blocks_loop
      rw [ite_eq_right (show ¬ it.iter.start < it.iter.end by
        show ¬ it.iter.start.val < it.iter.end.val
        omega)]
  | succ n ih =>
    by_cases hlt : it.iter.start.val < it.iter.end.val
    · have hblk : it.iter.start.val + 4 ≤ it.iter.end.val := by omega
      obtain ⟨s, hsv, hnext⟩ := step_next_some it h4 hblk
      -- the pass at the base of the block
      obtain ⟨v1, e1, u1, m1⟩ : ∃ v1,
          (if it.iter.start != 0#usize then ((do
            let i4 ← core.num.Usize.trailing_zeros it.iter.start
            let width ← 1#usize <<< i4
            let i5 ← engine.shards.ShardsRefMut.len (fields v)
            let i6 ← i5 - it.iter.start
            let count ← lift (core.cmp.impls.OrdUsize.min width i6)
            let i7 ← it.iter.start - width
            let (data, xor_within_back) ←
              engine.utils.xor_within (fields v) i7 it.iter.start count
            .ok (data.shard_count, data.shard_chunk_count, data.data,
              fun s2 => (xor_within_back { data with data := s2 }).data)) :
              RustM (Std.Usize × Std.Usize × Slice Chunk × (Slice Chunk → Slice Chunk)))
          else .ok (v.shard_count, v.shard_chunk_count, v.data, fun s2 => s2)) =
            .ok (v1.shard_count, v1.shard_chunk_count, v1.data, fun s2 => s2) ∧ Upd v v1 ∧
          ∀ (t : ExpLog), ∀ k < lanes v,
            (if it.iter.start != 0#usize then
              formal.environment.model.transform.derivative_pass XInst (els t v k) it.iter.start
            else .ok (els t v k)) = .ok (els t v1 k) := by
        by_cases h0 : 0 < it.iter.start.val
        · have h0' : (it.iter.start != 0#usize) = true := by
            rw [bne_iff_ne]
            rintro h
            rw [h] at h0
            exact absurd h0 (Nat.lt_irrefl 0)
          obtain ⟨tz, width, rest, x, v1, bk, g1, g2, g3, g4, g5, u, b, m⟩ :=
            pass_ok v it.iter.start hv h0 (by omega)
          refine ⟨v1, ?_, u, fun t k hk => ?_⟩
          · rw [ite_eq_left h0']
            simp only [Std.bind_ok, g1, g2, len_eq, g3, lift, g4]
            have g5' : engine.utils.xor_within (fields v) x it.iter.start
              (core.cmp.impls.OrdUsize.min width rest) = .ok (v1, bk) := g5
            rw [g5']
            simp only [Std.bind_ok, uncurry_apply_pair, b.data]
          · rw [ite_eq_left h0']
            exact m t k hk
        · have h0' : ¬ (it.iter.start != 0#usize) = true := by
            rw [bne_iff_ne, not_not]
            exact UScalar.eq_of_val_eq (by show it.iter.start.val = 0; omega)
          exact ⟨v, by rw [ite_eq_right h0'], Upd.refl v, fun t k hk => by rw [ite_eq_right h0']⟩
      obtain ⟨a, b, c, d, bk, bk1, ra, rb, rc, rd, v2, f1, f2, f3, u2, b2, m2⟩ :=
        leaf_ok v1 it.iter.start (u1.wf hv) (by rw [u1.1]; omega)
      have u12 := u1.trans u2
      obtain ⟨v3, e3, u3, m3⟩ := ih v2
        { iter := { start := s, «end» := it.iter.end }, step_by := it.step_by } (u12.wf hv) h4
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; exact hs)
        (by rw [u12.1]; exact hstop) hmax
      refine ⟨v3, ?_, u12.trans u3, fun t k hk => ?_⟩
      · unfold engine.utils.formal_derivative_loop0
        rw [hnext]
        simp only [Std.bind_ok, uncurry_apply_pair]
        rw [e1]
        simp only [Std.bind_ok, uncurry_apply_pair]
        have f1' : engine.shards.ShardsRefMut.dist4_mut (fields v1) it.iter.start 1#usize =
          .ok ((a, b, c, d), bk, bk1) := f1
        rw [f1']
        simp only [Std.bind_ok, uncurry_apply_pair, core.slice.Slice.iter_mut,
          MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter]
        rw [f2]
        simp only [Std.bind_ok, uncurry_apply_pair, b2.data, f3]
        exact e3
      · unfold formal.environment.model.transform.derivative_blocks_loop
        rw [ite_eq_left (show it.iter.start < it.iter.end from hlt), m1 t k hk]
        have m2' := m2 t k (by rw [u1.lanes]; exact hk)
        obtain ⟨s', g, gv⟩ := add_ok it.iter.start 4#usize (by
          show it.iter.start.val + 4 ≤ _
          scalar_tac)
        have : s' = s := UScalar.eq_of_val_eq (by rw [gv, hsv]; rfl)
        subst this
        simp only [Std.bind_ok, m2', g]
        exact m3 t k (by rw [u12.lanes]; exact hk)
    · refine ⟨v, ?_, Upd.refl v, fun t k hk => ?_⟩
      · unfold engine.utils.formal_derivative_loop0
        rw [step_next_none it (by omega)]
        simp only [Std.bind_ok, uncurry_apply_pair]
      · unfold formal.environment.model.transform.derivative_blocks_loop
        rw [ite_eq_right (show ¬ it.iter.start < it.iter.end from hlt)]

theorem passes_ok (n : Nat) (v : View) (it : core.ops.range.Range Std.Usize)
    (back : Slice Chunk → Slice Chunk) (hv : WF v)
    (hend : it.end = v.shard_count) (hn : v.shard_count.val - it.start.val = n)
    (h0 : 0 < it.start.val) :
    ∃ v', engine.utils.formal_derivative_loop1 it back v.shard_count v.shard_chunk_count v.data =
        .ok (v'.shard_count, v'.shard_chunk_count, v'.data, back) ∧ Upd v v' ∧
      ∀ (t : ExpLog), ∀ k < lanes v,
        formal.environment.model.transform.derivative_passes_loop XInst (els t v k) v.shard_count
          it.start = .ok (els t v' k) := by
  have hmax := v.shard_count.hBounds
  induction n generalizing v it with
  | zero =>
    refine ⟨v, ?_, Upd.refl v, fun t k hk => ?_⟩
    · unfold engine.utils.formal_derivative_loop1
      rw [range_next_none it (by rw [hend]; omega)]
      simp only [Std.bind_ok, uncurry_apply_pair]
    · unfold formal.environment.model.transform.derivative_passes_loop
      rw [ite_eq_right (show ¬ it.start < v.shard_count by
        show ¬ it.start.val < v.shard_count.val
        omega)]
  | succ n ih =>
    have hlt : it.start.val < v.shard_count.val := by omega
    obtain ⟨s, hsv, hnext⟩ := range_next_some it (by rw [hend]; exact hlt)
    obtain ⟨tz, width, rest, x, v1, bk, g1, g2, g3, g4, g5, u1, b, m1⟩ := pass_ok v it.start hv h0
      hlt
    obtain ⟨v2, e2, u2, m2⟩ := ih v1 { start := s, «end» := it.end } (u1.wf hv)
      (by rw [u1.1]; exact hend) (by rw [u1.1]; dsimp only; omega) (by dsimp only; omega)
      (by rw [u1.1]; exact hmax)
    refine ⟨v2, ?_, u1.trans u2, fun t k hk => ?_⟩
    · unfold engine.utils.formal_derivative_loop1
      rw [hnext]
      simp only [Std.bind_ok, uncurry_apply_pair, g1, g2, len_eq, g3, lift, g4]
      have g5' : engine.utils.xor_within (fields v) x it.start
        (core.cmp.impls.OrdUsize.min width rest) = .ok (v1, bk) := g5
      rw [g5']
      simp only [Std.bind_ok, uncurry_apply_pair, b.data]
      exact e2
    · unfold formal.environment.model.transform.derivative_passes_loop
      rw [ite_eq_left (show it.start < v.shard_count from hlt)]
      obtain ⟨s', g, gv⟩ := add_ok it.start 1#usize (by
        show it.start.val + 1 ≤ _
        scalar_tac)
      have : s' = s := UScalar.eq_of_val_eq (by rw [gv, hsv]; rfl)
      subst this
      have m1' := m1 t k hk
      simp only [Std.bind_ok, m1', g]
      have := m2 t k (by rw [u1.lanes]; exact hk)
      rw [u1.1] at this
      exact this

/-- `utils::formal_derivative` is the model's on every lane. -/
theorem formal_derivative.lanes (t : ExpLog) (sk : SkewT) (v : View) (hv : WF v) :
    engine.utils.formal_derivative v ⦃ v' back => Upd v v' ∧ Back v back ∧
      Refines t sk v v' WInst.formal_derivative ⦄ := by
  have hc := v.shard_count.hBounds
  obtain ⟨i1, h1, h1v⟩ : ∃ z : Std.Usize, (v.shard_count / 4#usize : RustM Std.Usize) = .ok z ∧
      z.val = v.shard_count.val / 4 := by
    apply exists_of_spec
    step as ⟨z, hz⟩
    exact hz
  obtain ⟨fused, h2, h2v⟩ := mul_ok i1 4#usize (by show i1.val * 4 ≤ _; scalar_tac)
  have h2v' : fused.val = i1.val * 4 := h2v
  obtain ⟨it, h3, h3a, h3b⟩ := exists_of_spec
    (core.iter.traits.iterator.Iterator.step_by.trait_default.spec
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      ({ start := 0#usize, «end» := fused } : core.ops.range.Range Std.Usize) 4#usize (by decide))
  obtain ⟨v1, e1, u1, m1⟩ := blocks_ok _ v it (fun s => s) fused hv h3b (by rw [h3a])
    (Nat.le_refl _) ⟨i1.val, by omega⟩ (by rw [h3a]; exact Nat.dvd_zero _) (by omega)
  have hmx := core.cmp.impls.OrdUsize.max_val fused 1#usize
  have hmx' : (core.cmp.impls.OrdUsize.max fused 1#usize).val = Max.max fused.val 1 := hmx
  obtain ⟨v2, e2, u2, m2⟩ := passes_ok _ v1
    { start := core.cmp.impls.OrdUsize.max fused 1#usize, «end» := v1.shard_count } (fun s => s)
    (u1.wf hv) rfl rfl (by dsimp only; omega)
  unfold engine.utils.formal_derivative
  simp only [Std.bind_ok, len_eq, h1, h2, h3, e1, uncurry_apply_pair, lift, e2, WP.spec_ok,
    WP.uncurry'_pair]
  refine ⟨u1.trans u2, fun _ => rfl, fun k hk => ?_⟩
  show formal.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelScheduleWork.formal_derivative
    (work t sk v k) = _
  unfold formal.environment.model.rate.ElementWork.Insts.Commonware_cryptographyReed_solomonFormalEnvironmentModelScheduleWork.formal_derivative
  have hm : formal.environment.model.transform.formal_derivative XInst (els t v k) 0#usize =
      .ok (els t v2 k) := by
    unfold formal.environment.model.transform.formal_derivative
    have hs := shard_count_els t v k
    have hs1 := shard_count_els t v1 k
    have m1' := m1 t k hk
    rw [h3a] at m1'
    have m2' := m2 t k (by rw [u1.lanes]; exact hk)
    simp only [Std.bind_ok, hs, h1, h2, formal.environment.model.transform.derivative_blocks, m1',
      formal.environment.model.transform.derivative_passes, hs1]
    by_cases h0 : fused = 0#usize
    · rw [ite_eq_left h0]
      have : core.cmp.impls.OrdUsize.max fused 1#usize = 1#usize := by
        apply UScalar.eq_of_val_eq
        rw [hmx', h0]
        rfl
      rw [this] at m2'
      exact m2'
    · rw [ite_eq_right h0]
      have hpos : fused.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      have : core.cmp.impls.OrdUsize.max fused 1#usize = fused := by
        apply UScalar.eq_of_val_eq
        rw [hmx']
        omega
      rw [this] at m2'
      exact m2'
  simp only [work, hm, Std.bind_ok]

end
end
end commonware_cryptography.reed_solomon.production
