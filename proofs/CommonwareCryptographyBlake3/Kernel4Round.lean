import CommonwareCryptographyBlake3.Kernel4Ops

/-! # Four compressions at once

`compress_4x_u32x4_mem` keeps word `w` of four states in register `w`: each lane goes through the
compression of the model. Checked; nothing here is trusted. -/

set_option maxHeartbeats 1000000

namespace Blake3.Kernel4Round
open Aeneas Aeneas.Std Result WP
open commonware_cryptography_blake3
open Kernel4Ops

/-- Lane `l` of the registers `V` holds the words `v`. -/
def Lane {n : Usize} (V : Array Reg n) (l : Nat) (v : Array U32 n) : Prop :=
  ∀ i < n.val, V.val[i]!.val[l]! = v.val[i]!

theorem Lane.set {n : Usize} {V : Array Reg n} {l : Nat} {v : Array U32 n} (h : Lane V l v)
    (i : Usize) {X : Reg} {x : U32} (hx : X.val[l]! = x) : Lane (V.set i X) l (v.set i x) := by
  intro j hj
  have h1 : j < V.val.length := by simpa using hj
  have h2 : j < v.val.length := by simpa using hj
  have := h j hj
  simp only [Array.set_val_eq]
  by_cases e : i.val = j
  · subst e; rw [getElem!_pos (V.val.set _ _) _ (by simpa using h1), getElem!_pos (v.val.set _ _) _ (by simpa using h2),
      List.getElem_set_self, List.getElem_set_self, hx]
  · simpa [e] using this

theorem add_right_comm (a b c : U32) :
    core.num.U32.wrapping_add (core.num.U32.wrapping_add a c) b =
      core.num.U32.wrapping_add (core.num.U32.wrapping_add a b) c := by
  apply UScalar.eq_of_val_eq
  simp only [core.num.U32.wrapping_add_val_eq]
  simp [Nat.add_right_comm]

/-- Reading word `S` of the four messages. -/
theorem msg (m : Array U32 64#usize) (S : Usize) (h : S.val < 16) :
    ∃ (i i1 : Usize) (s : Slice U32) (w : Reg), S * 4#usize = ok i ∧ i + 4#usize = ok i1 ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U32)) m { start := i, «end» := i1 } = ok s ∧
      SI.u32x4_load () s = ok w ∧ ∀ l < 4, w.val[l]! = m.val[S.val * 4 + l]! := by
  obtain ⟨a, ha, ha'⟩ := of_spec (Usize.mul_spec (x := S) (y := 4#usize) (by scalar_tac))
  obtain ⟨b, hb, hb'⟩ := of_spec (Usize.add_spec (x := a) (y := 4#usize) (by scalar_tac))
  have ha' : a.val = S.val * 4 := ha'
  have hb' : b.val = a.val + 4 := hb'
  obtain ⟨s, hs, hs'⟩ := aslice m a b (by omega) (by show _ ≤ 64; omega)
  have hl : s.val.length = 4 := by rw [hs']; simp; omega
  obtain ⟨w, hw, hw'⟩ := load s (by omega)
  refine ⟨a, b, s, w, ha, hb, hs, hw, fun l hl => ?_⟩
  rw [hw', hs', ← ha']
  have : l < b.val - a.val := by omega
  simp [hl, this]

theorem g1 (hr : RotateRight) (SX SY a b c d : Usize) (hx : SX.val < 16) (hy : SY.val < 16)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16)
    (V : Array Reg 16#usize) (m : Array U32 64#usize) :
    ∃ V', simd.g1_u32x4_mem SX SY SI () V a b c d m = ok V' ∧ ∀ l < 4, ∀ v, Lane V l v →
      ∀ x y, x = m.val[SX.val * 4 + l]! → y = m.val[SY.val * 4 + l]! →
      ∃ v', lawful.environment.model.g v a b c d x y = ok v' ∧ Lane V' l v' := by
  unfold simd.g1_u32x4_mem
  obtain ⟨i, i1, s, t1, e1, e2, e3, e4, M1⟩ := msg m SX hx
  obtain ⟨i2, i3, s1, t17, f1, f2, f3, f4, M2⟩ := msg m SY hy
  rw [index_eq V a ha, Aeneas.Std.bind_ok, e1, Aeneas.Std.bind_ok, e2, Aeneas.Std.bind_ok, e3, Aeneas.Std.bind_ok, e4, Aeneas.Std.bind_ok]
  obtain ⟨t2, h2, L2⟩ := add V.val[a.val]! t1
  rw [h2, Aeneas.Std.bind_ok, index_eq V b hb, Aeneas.Std.bind_ok]
  obtain ⟨t4, h4, L4⟩ := add t2 V.val[b.val]!
  rw [h4, Aeneas.Std.bind_ok, update_eq V a t4 ha, Aeneas.Std.bind_ok]
  generalize hV1 : V.set a t4 = V1
  rw [index_eq V1 d hd, Aeneas.Std.bind_ok, index_eq V1 a ha, Aeneas.Std.bind_ok]
  obtain ⟨q1, e1', X1⟩ := xor V1.val[d.val]! V1.val[a.val]!
  obtain ⟨r1, g1, R1⟩ := rot hr 16#u32 (by decide) q1
  rw [e1', Aeneas.Std.bind_ok, g1, Aeneas.Std.bind_ok, update_eq V1 d r1 hd, Aeneas.Std.bind_ok]
  generalize hV2 : V1.set d r1 = V2
  rw [index_eq V2 c hc, Aeneas.Std.bind_ok, index_eq V2 d hd, Aeneas.Std.bind_ok]
  obtain ⟨r2, g2, R2⟩ := add V2.val[c.val]! V2.val[d.val]!
  rw [g2, Aeneas.Std.bind_ok, update_eq V2 c r2 hc, Aeneas.Std.bind_ok]
  generalize hV3 : V2.set c r2 = V3
  rw [index_eq V3 b hb, Aeneas.Std.bind_ok, index_eq V3 c hc, Aeneas.Std.bind_ok]
  obtain ⟨q3, e3', X3⟩ := xor V3.val[b.val]! V3.val[c.val]!
  obtain ⟨r3, g3, R3⟩ := rot hr 12#u32 (by decide) q3
  rw [e3', Aeneas.Std.bind_ok, g3, Aeneas.Std.bind_ok, update_eq V3 b r3 hb, Aeneas.Std.bind_ok]
  generalize hV4 : V3.set b r3 = V4
  rw [index_eq V4 a ha, Aeneas.Std.bind_ok, f1, Aeneas.Std.bind_ok, f2, Aeneas.Std.bind_ok, f3, Aeneas.Std.bind_ok, f4, Aeneas.Std.bind_ok]
  obtain ⟨q4, e4', X4⟩ := add V4.val[a.val]! t17
  rw [e4', Aeneas.Std.bind_ok, index_eq V4 b hb, Aeneas.Std.bind_ok]
  obtain ⟨r4, g4, R4⟩ := add q4 V4.val[b.val]!
  rw [g4, Aeneas.Std.bind_ok, update_eq V4 a r4 ha, Aeneas.Std.bind_ok]
  generalize hV5 : V4.set a r4 = V5
  rw [index_eq V5 d hd, Aeneas.Std.bind_ok, index_eq V5 a ha, Aeneas.Std.bind_ok]
  obtain ⟨q5, e5', X5⟩ := xor V5.val[d.val]! V5.val[a.val]!
  obtain ⟨r5, g5, R5⟩ := rot hr 8#u32 (by decide) q5
  rw [e5', Aeneas.Std.bind_ok, g5, Aeneas.Std.bind_ok, update_eq V5 d r5 hd, Aeneas.Std.bind_ok]
  generalize hV6 : V5.set d r5 = V6
  rw [index_eq V6 c hc, Aeneas.Std.bind_ok, index_eq V6 d hd, Aeneas.Std.bind_ok]
  obtain ⟨r6, g6, R6⟩ := add V6.val[c.val]! V6.val[d.val]!
  rw [g6, Aeneas.Std.bind_ok, update_eq V6 c r6 hc, Aeneas.Std.bind_ok]
  generalize hV7 : V6.set c r6 = V7
  rw [index_eq V7 b hb, Aeneas.Std.bind_ok, index_eq V7 c hc, Aeneas.Std.bind_ok]
  obtain ⟨q7, e7', X7⟩ := xor V7.val[b.val]! V7.val[c.val]!
  obtain ⟨r7, g7, R7⟩ := rot hr 7#u32 (by decide) q7
  rw [e7', Aeneas.Std.bind_ok, g7, Aeneas.Std.bind_ok]
  refine ⟨_, update_eq _ _ _ hb, ?_⟩
  intro l hl v h0 x y hx' hy'
  have K1 := h0.set a (L4 l hl)
  rw [L2 l hl, h0 a.val ha, h0 b.val hb, M1 l hl, ← hx', add_right_comm v.val[a.val]! v.val[b.val]! x, hV1] at K1
  generalize hv1 : v.set _ _ = v1 at K1
  have K2 := K1.set d (R1 l hl)
  rw [X1 l hl, K1 d.val hd, K1 a.val ha, hV2] at K2
  generalize hv2 : v1.set _ _ = v2 at K2
  have K3 := K2.set c (R2 l hl)
  rw [K2 c.val hc, K2 d.val hd, hV3] at K3
  generalize hv3 : v2.set _ _ = v3 at K3
  have K4 := K3.set b (R3 l hl)
  rw [X3 l hl, K3 b.val hb, K3 c.val hc, hV4] at K4
  generalize hv4 : v3.set _ _ = v4 at K4
  have K5 := K4.set a (R4 l hl)
  rw [X4 l hl, K4 a.val ha, K4 b.val hb, M2 l hl, ← hy', add_right_comm v4.val[a.val]! v4.val[b.val]! y, hV5] at K5
  generalize hv5 : v4.set _ _ = v5 at K5
  have K6 := K5.set d (R5 l hl)
  rw [X5 l hl, K5 d.val hd, K5 a.val ha, hV6] at K6
  generalize hv6 : v5.set _ _ = v6 at K6
  have K7 := K6.set c (R6 l hl)
  rw [K6 c.val hc, K6 d.val hd, hV7] at K7
  generalize hv7 : v6.set _ _ = v7 at K7
  have K8 := K7.set b (R7 l hl)
  rw [X7 l hl, K7 b.val hb, K7 c.val hc] at K8
  generalize hv8 : v7.set _ _ = v8 at K8
  refine ⟨_, ?_, K8⟩
  unfold lawful.environment.model.g
  simp only [index_eq (α := U32) (n := 16#usize) _ a ha, index_eq (α := U32) (n := 16#usize) _ b hb, index_eq (α := U32) (n := 16#usize) _ c hc, index_eq (α := U32) (n := 16#usize) _ d hd, update_eq (α := U32) (n := 16#usize) _ a _ ha,
    update_eq (α := U32) (n := 16#usize) _ b _ hb, update_eq (α := U32) (n := 16#usize) _ c _ hc, update_eq (α := U32) (n := 16#usize) _ d _ hd, Aeneas.Std.bind_ok, lift,
    hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8]

/-- A round of the kernel, given where the words of its message are. -/
noncomputable def round4 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : Usize) (V : Array Reg 16#usize)
    (m : Array U32 64#usize) : Result (Array Reg 16#usize) := do
  let V ← simd.g1_u32x4_mem s0 s1 SI () V 0#usize 4#usize 8#usize 12#usize m
  let V ← simd.g1_u32x4_mem s2 s3 SI () V 1#usize 5#usize 9#usize 13#usize m
  let V ← simd.g1_u32x4_mem s4 s5 SI () V 2#usize 6#usize 10#usize 14#usize m
  let V ← simd.g1_u32x4_mem s6 s7 SI () V 3#usize 7#usize 11#usize 15#usize m
  let V ← simd.g1_u32x4_mem s8 s9 SI () V 0#usize 5#usize 10#usize 15#usize m
  let V ← simd.g1_u32x4_mem s10 s11 SI () V 1#usize 6#usize 11#usize 12#usize m
  let V ← simd.g1_u32x4_mem s12 s13 SI () V 2#usize 7#usize 8#usize 13#usize m
  let V ← simd.g1_u32x4_mem s14 s15 SI () V 3#usize 4#usize 9#usize 14#usize m
  ok V

/-- In lane `l` of the buffer `m`, word `i` of the message `mm` is word `s[i]`. -/
def Msg (m : Array U32 64#usize) (l : Nat) (s : List Usize) (mm : Array U32 16#usize) : Prop :=
  ∀ i < 16, mm.val[i]! = m.val[(s[i]!).val * 4 + l]!

theorem round (hr : RotateRight) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : Usize)
    (hs : ∀ i < 16, ([s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] : List Usize)[i]!.val < 16)
    (V : Array Reg 16#usize) (m : Array U32 64#usize) :
    ∃ V', round4 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 V m = ok V' ∧ ∀ l < 4, ∀ v mm, Lane V l v →
      Msg m l [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] mm →
      ∃ v', lawful.environment.model.round v mm = ok v' ∧ Lane V' l v' := by
  obtain ⟨V1, e0, L0⟩ := g1 hr s0 s1 0#usize 4#usize 8#usize 12#usize (hs 0 (by decide)) (hs 1 (by decide))
    (by decide) (by decide) (by decide) (by decide) V m
  obtain ⟨V2, e1, L1⟩ := g1 hr s2 s3 1#usize 5#usize 9#usize 13#usize (hs 2 (by decide)) (hs 3 (by decide))
    (by decide) (by decide) (by decide) (by decide) V1 m
  obtain ⟨V3, e2, L2⟩ := g1 hr s4 s5 2#usize 6#usize 10#usize 14#usize (hs 4 (by decide)) (hs 5 (by decide))
    (by decide) (by decide) (by decide) (by decide) V2 m
  obtain ⟨V4, e3, L3⟩ := g1 hr s6 s7 3#usize 7#usize 11#usize 15#usize (hs 6 (by decide)) (hs 7 (by decide))
    (by decide) (by decide) (by decide) (by decide) V3 m
  obtain ⟨V5, e4, L4⟩ := g1 hr s8 s9 0#usize 5#usize 10#usize 15#usize (hs 8 (by decide)) (hs 9 (by decide))
    (by decide) (by decide) (by decide) (by decide) V4 m
  obtain ⟨V6, e5, L5⟩ := g1 hr s10 s11 1#usize 6#usize 11#usize 12#usize (hs 10 (by decide)) (hs 11 (by decide))
    (by decide) (by decide) (by decide) (by decide) V5 m
  obtain ⟨V7, e6, L6⟩ := g1 hr s12 s13 2#usize 7#usize 8#usize 13#usize (hs 12 (by decide)) (hs 13 (by decide))
    (by decide) (by decide) (by decide) (by decide) V6 m
  obtain ⟨V8, e7, L7⟩ := g1 hr s14 s15 3#usize 4#usize 9#usize 14#usize (hs 14 (by decide)) (hs 15 (by decide))
    (by decide) (by decide) (by decide) (by decide) V7 m
  refine ⟨V8, ?_, ?_⟩
  · unfold round4
    rw [e0, Aeneas.Std.bind_ok, e1, Aeneas.Std.bind_ok, e2, Aeneas.Std.bind_ok, e3, Aeneas.Std.bind_ok, e4, Aeneas.Std.bind_ok, e5, Aeneas.Std.bind_ok, e6, Aeneas.Std.bind_ok, e7, Aeneas.Std.bind_ok]
  · intro l hl v mm hv hm
    obtain ⟨v1, f0, K1⟩ := L0 l hl v hv _ _ (hm 0 (by decide)) (hm 1 (by decide))
    obtain ⟨v2, f1, K2⟩ := L1 l hl v1 K1 _ _ (hm 2 (by decide)) (hm 3 (by decide))
    obtain ⟨v3, f2, K3⟩ := L2 l hl v2 K2 _ _ (hm 4 (by decide)) (hm 5 (by decide))
    obtain ⟨v4, f3, K4⟩ := L3 l hl v3 K3 _ _ (hm 6 (by decide)) (hm 7 (by decide))
    obtain ⟨v5, f4, K5⟩ := L4 l hl v4 K4 _ _ (hm 8 (by decide)) (hm 9 (by decide))
    obtain ⟨v6, f5, K6⟩ := L5 l hl v5 K5 _ _ (hm 10 (by decide)) (hm 11 (by decide))
    obtain ⟨v7, f6, K7⟩ := L6 l hl v6 K6 _ _ (hm 12 (by decide)) (hm 13 (by decide))
    obtain ⟨v8, f7, K8⟩ := L7 l hl v7 K7 _ _ (hm 14 (by decide)) (hm 15 (by decide))
    refine ⟨v8, ?_, K8⟩
    unfold lawful.environment.model.round
    have ix : ∀ (i : Usize) (k : Nat), i.val = k → k < 16 →
        Array.index_usize mm i = ok mm.val[k]! := fun i k h hk => h ▸ index_eq mm i (by rw [h]; exact hk)
    rw [ix 0#usize 0 rfl (by decide), Aeneas.Std.bind_ok, ix 1#usize 1 rfl (by decide), Aeneas.Std.bind_ok, f0, Aeneas.Std.bind_ok,
      ix 2#usize 2 rfl (by decide), Aeneas.Std.bind_ok, ix 3#usize 3 rfl (by decide), Aeneas.Std.bind_ok, f1, Aeneas.Std.bind_ok,
      ix 4#usize 4 rfl (by decide), Aeneas.Std.bind_ok, ix 5#usize 5 rfl (by decide), Aeneas.Std.bind_ok, f2, Aeneas.Std.bind_ok,
      ix 6#usize 6 rfl (by decide), Aeneas.Std.bind_ok, ix 7#usize 7 rfl (by decide), Aeneas.Std.bind_ok, f3, Aeneas.Std.bind_ok,
      ix 8#usize 8 rfl (by decide), Aeneas.Std.bind_ok, ix 9#usize 9 rfl (by decide), Aeneas.Std.bind_ok, f4, Aeneas.Std.bind_ok,
      ix 10#usize 10 rfl (by decide), Aeneas.Std.bind_ok, ix 11#usize 11 rfl (by decide), Aeneas.Std.bind_ok, f5, Aeneas.Std.bind_ok,
      ix 12#usize 12 rfl (by decide), Aeneas.Std.bind_ok, ix 13#usize 13 rfl (by decide), Aeneas.Std.bind_ok, f6, Aeneas.Std.bind_ok,
      ix 14#usize 14 rfl (by decide), Aeneas.Std.bind_ok, ix 15#usize 15 rfl (by decide), Aeneas.Std.bind_ok, f7]

/-- The feed-forward of the kernel. -/
theorem final (V : Array Reg 16#usize) : ∀ (k : Nat) (i : Usize) (CV : Array Reg 8#usize),
    8 - i.val = k → i.val ≤ 8 → ∃ CV' : Array Reg 8#usize,
      simd.compress_4x_u32x4_mem_loop SI { start := i, «end» := 8#usize } () CV V = ok CV' ∧
      ∀ j < 8, ∀ l < 4, CV'.val[j]!.val[l]! =
        if j < i.val then CV.val[j]!.val[l]! else V.val[j]!.val[l]! ^^^ V.val[j + 8]!.val[l]! := by
  intro k
  induction k with
  | zero =>
    intro i CV hk hi
    refine ⟨CV, ?_, fun j hj l hl => by rw [ite_eq_left (by omega)]⟩
    rw [simd.compress_4x_u32x4_mem_loop.eq_1, next_none _ _ (by show 8 ≤ _; omega), Aeneas.Std.bind_ok]
    rfl
  | succ k ih =>
    intro i CV hk hi
    obtain ⟨i', hi', hn⟩ := next_some i 8#usize (by show _ < 8; omega)
    obtain ⟨p, hp, hp'⟩ := of_spec (Usize.add_spec (x := i) (y := 8#usize) (by scalar_tac))
    have hp' : p.val = i.val + 8 := hp'
    obtain ⟨w, hw, L⟩ := xor V.val[i.val]! V.val[p.val]!
    obtain ⟨CV', h1, h2⟩ := ih i' (CV.set i w) (by omega) (by omega)
    refine ⟨CV', ?_, fun j hj l hl => ?_⟩
    · rw [simd.compress_4x_u32x4_mem_loop.eq_1, hn, Aeneas.Std.bind_ok]
      show Aeneas.Std.bind (Array.index_usize V i) _ = _
      rw [index_eq V i (by show _ < 16; omega), Aeneas.Std.bind_ok, hp, Aeneas.Std.bind_ok,
        index_eq V p (by show _ < 16; omega), Aeneas.Std.bind_ok, hw, Aeneas.Std.bind_ok,
        update_eq CV i w (by show _ < 8; omega), Aeneas.Std.bind_ok, h1]
    · have hc : CV.val.length = 8 := by simp
      rw [h2 j hj l hl, hi', Array.set_val_eq]
      rcases Nat.lt_trichotomy j i.val with h | h | h
      · rw [ite_eq_left (by omega), ite_eq_left h]; simp [show i.val ≠ j by omega]
      · subst h
        rw [ite_eq_left (by omega), ite_eq_right (by omega), getElem!_pos (CV.val.set _ _) _ (by simp; omega), List.getElem_set_self, L l hl, hp']
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end Blake3.Kernel4Round
