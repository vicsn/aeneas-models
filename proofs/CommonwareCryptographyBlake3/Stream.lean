import CommonwareCryptographyBlake3.StreamCore

/-! # The incremental hasher

`Hasher::update` cuts its input into aligned subtrees of at most 32 chunks, and any sequence of
updates gives the tree over their concatenation. Checked; nothing here is trusted. -/

namespace Blake3.Stream
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3
open Blake3.StreamCore
set_option linter.unusedSimpArgs false

/-! ## The merge loops -/

theorem isMerge_chunk : IsMerge Hasher.add_chunk_chaining_value_loop := fun s cv n => by
  rw [Hasher.add_chunk_chaining_value_loop.eq_1]

/-- The inlined merge loop, over a hasher. -/
noncomputable def F0 (s : Hasher) (cv : Cv) (n : U64) : Result (Hasher × Cv) := do
  let (a, i, a1, i1, i2, i3, a2, a3, i4, i5, cv1) ←
    Hasher.update_loop0_loop0 s.chunk_state.cv s.chunk_state.chunk_counter s.chunk_state.buf
      s.chunk_state.buf_len s.chunk_state.blocks_compressed s.chunk_state.flags s.key s.cv_stack
      s.cv_stack_len s.initial_chunk_counter cv n
  ok ({ chunk_state := { cv := a, chunk_counter := i, buf := a1, buf_len := i1,
                         blocks_compressed := i2, flags := i3 },
        key := a2, cv_stack := a3, cv_stack_len := i4, initial_chunk_counter := i5 }, cv1)

theorem isMerge_loop : IsMerge F0 := fun s cv n => by
  unfold F0
  rw [Hasher.update_loop0_loop0.eq_1]
  refine Eq.trans (assoc _ _ _) ?_
  refine bind_eq rfl (Eq.symm (bind_eq rfl ?_))
  split
  · refine Eq.symm (Eq.trans (assoc _ _ _) (bind_congr fun x => ?_))
    refine Eq.trans (assoc _ _ _) (bind_congr fun cv1 => ?_)
    exact assoc _ _ _
  · simp

theorem inner {s s' : Hasher} {cv cv' n} (h : F0 s cv n = ok (s', cv')) :
    Hasher.update_loop0_loop0 s.chunk_state.cv s.chunk_state.chunk_counter s.chunk_state.buf
      s.chunk_state.buf_len s.chunk_state.blocks_compressed s.chunk_state.flags s.key s.cv_stack
      s.cv_stack_len s.initial_chunk_counter cv n =
    ok (s'.chunk_state.cv, s'.chunk_state.chunk_counter, s'.chunk_state.buf,
      s'.chunk_state.buf_len, s'.chunk_state.blocks_compressed, s'.chunk_state.flags, s'.key,
      s'.cv_stack, s'.cv_stack_len, s'.initial_chunk_counter, cv') := by
  unfold F0 at h
  obtain ⟨v, e, h⟩ := ok_of_bind h
  replace h := Prod.mk.inj (Result.ok.injEq.mp h)
  obtain ⟨rfl, rfl⟩ := h
  exact e

/-! ## The loops over subtrees -/

/-- The size that a turn chooses: a power of two that divides the counter and leaves a byte. -/
theorem size (n : Usize) (ctr : U64) (h : 1024 < n.val) :
    ∃ i rf p lg pow al sh k, n - 1#usize = ok i ∧ i / CHUNK_LEN = ok rf ∧
      core.cmp.impls.OrdUsize.min rf 32#usize = p ∧ core.num.Usize.ilog2 p = ok lg ∧
      1#usize <<< lg = ok pow ∧
      (if ctr = 0#u64 then ok pow
       else do
        let i4 ← lift (core.num.U64.trailing_zeros ctr)
        let i5 ← lift (core.cmp.impls.OrdU32.min i4 5#u32)
        let i6 ← 1#usize <<< i5
        ok (core.cmp.impls.OrdUsize.min pow i6)) = ok al ∧
      core.num.Usize.trailing_zeros al = sh ∧ al.val = 2 ^ k ∧ sh.val = k ∧
      2 ^ k ∣ ctr.val ∧ 2 ^ k * 1024 < n.val := by
  obtain ⟨i, rf, h1, h2, e2⟩ := full n h
  have e3 := min_usize rf 32#usize
  generalize hpe : core.cmp.impls.OrdUsize.min rf 32#usize = p at e3
  replace e3 : p.val = min rf.val 32 := by simpa using e3
  have hp0 : p.val ≠ 0 := by omega
  have hlg : p.val.log2 < 6 := (Nat.log2_lt hp0).2 (by omega)
  have hlp : 2 ^ p.val.log2 ≤ p.val := Nat.log2_self_le hp0
  obtain ⟨lg, h4, e4⟩ := ilog2 hp0
  have small : ∀ {x : Nat}, x ≤ 5 → 2 ^ x ≤ Usize.max := fun {x} hx =>
    (Nat.pow_le_pow_right (by omega) hx).trans (by scalar_tac)
  obtain ⟨pow, h5, e5⟩ := shl (small (x := lg.val) (by omega))
  rw [e4] at e5
  have key : ∃ al k, (if ctr = 0#u64 then ok pow
       else do
        let i4 ← lift (core.num.U64.trailing_zeros ctr)
        let i5 ← lift (core.cmp.impls.OrdU32.min i4 5#u32)
        let i6 ← 1#usize <<< i5
        ok (core.cmp.impls.OrdUsize.min pow i6)) = ok al ∧ al.val = 2 ^ k ∧
      2 ^ k ∣ ctr.val ∧ k ≤ p.val.log2 := by
    by_cases hc : ctr = 0#u64
    · exact ⟨pow, _, by rw [ite_eq_left hc], e5, by rw [hc]; simp, Nat.le_refl _⟩
    · have em : (core.cmp.impls.OrdU32.min (core.num.U64.trailing_zeros ctr) 5#u32).val =
          min (Nat.trailingZeros 64 ctr.val) 5 := by rw [min_u32, tz_u64]; simp
      obtain ⟨y, hy, ey⟩ := shl (small (Nat.le_trans em.le (Nat.min_le_right _ _)))
      rw [em] at ey
      have ea : (core.cmp.impls.OrdUsize.min pow y).val =
          2 ^ min p.val.log2 (min (Nat.trailingZeros 64 ctr.val) 5) := by
        rw [min_usize, e5, ey]
        rcases Nat.le_total p.val.log2 (min (Nat.trailingZeros 64 ctr.val) 5) with h | h
        · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.pow_le_pow_right (by omega) h)]
        · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.pow_le_pow_right (by omega) h)]
      refine ⟨_, _, ?_, ea, (pow_dvd_pow 2 (by omega)).trans (tz_dvd 64 _), by omega⟩
      rw [ite_eq_right hc]
      exact bind_eq rfl (bind_eq rfl (bind_eq hy rfl))
  obtain ⟨al, k, h6, e6, hd, hk⟩ := key
  refine ⟨i, rf, p, lg, pow, al, _, k, h1, h2, hpe, h4, h5, h6, rfl, e6, ?_, hd, ?_⟩
  · have hb : 32 ≤ Usize.numBits ∧ Usize.numBits ≤ 64 := by
      simp only [Usize.numBits, UScalarTy.numBits]
      rcases System.Platform.numBits_eq with h | h <;> omega
    unfold core.num.Usize.trailing_zeros
    rw [u32_mk _ ((tz_le _ _).trans hb.2), e6, tz_pow (by omega)]
  · have : 2 ^ k ≤ 2 ^ p.val.log2 := Nat.pow_le_pow_right (by omega) hk
    omega

theorem isLoop0 (hp : ParentSpec) (ht : TreeSpec) (ho : OneShot) {CS} (hs : ChunkStateSpec CS) :
    IsLoop CS Hasher.update_loop0 := by
  intro s key flags l i
  induction hn : i.val.length using Nat.strong_induction_on generalizing s l i with
  | _ n ih =>
    subst hn
    intro H h0 hb
    rw [Hasher.update_loop0.eq_1]
    simp only []
    by_cases hlt : 1024 < i.val.length
    · obtain ⟨i1, rf, p, lg, pow, al, sh, k, h1, h2, h3, h4, h5, h6, h7, e1, e2, hd, hl⟩ :=
        size (Slice.len i) s.chunk_state.chunk_counter (by simpa using hlt)
      obtain ⟨sb, r, i', cv, ctr, m, n, cv', a, m', c1, c2, c3, c4, c5, c6, c7, c8, c9, H', h0',
        hlt', e⟩ := turn hp ht ho hs isMerge_loop H i hb e1 hd (by simpa using hl) e2
      rw [ite_eq_left (by simp [global_simps]; scalar_tac)]
      obtain ⟨s2, i2, l2, d1, d2, d3, d4, d5⟩ := ih _ hlt' i' rfl H' h0'
        (by rw [List.append_assoc, e]; exact hb)
      refine ⟨s2, i2, l2, ?_, d2, d3, d4, by rw [d5, List.append_assoc, e]⟩
      subst h3 h7
      exact bind_eq h1 <| bind_eq h2 <| bind_eq rfl <| bind_eq h4 <| bind_eq h5 <| bind_eq h6 <|
        bind_eq c1 <| bind_eq c2 <| bind_eq c3 <| bind_eq c4 <| bind_eq rfl <| bind_eq c5 <|
        bind_eq c6 <| bind_eq rfl <| bind_eq c7 <| bind_eq (inner c8) <| bind_eq c9 d1
    · rw [ite_eq_right (by simp [global_simps]; scalar_tac)]
      exact ⟨s, i, l, rfl, H, h0, by omega, rfl⟩

theorem loop1_loop0_eq : @Hasher.update_loop1_loop0 = @Hasher.update_loop0_loop0 := by
  delta Hasher.update_loop1_loop0 Hasher.update_loop0_loop0
  rfl

set_option maxHeartbeats 2000000 in
theorem loop1_eq : @Hasher.update_loop1 = @Hasher.update_loop0 := by
  delta Hasher.update_loop1 Hasher.update_loop0
  simp only [loop1_loop0_eq]

theorem isLoop1 (hp : ParentSpec) (ht : TreeSpec) (ho : OneShot) {CS} (hs : ChunkStateSpec CS) :
    IsLoop CS Hasher.update_loop1 := loop1_eq ▸ isLoop0 hp ht ho hs

/-! ## The whole update -/

theorem update (hp : ParentSpec) (ht : TreeSpec) {CS} (hs : ChunkStateSpec CS)
    (h0 : IsLoop CS Hasher.update_loop0) (h1 : IsLoop CS Hasher.update_loop1)
    {h key flags l} (s : Slice U8) (H : HS CS h key flags l)
    (hb : l.length + s.val.length ≤ Usize.max) :
    ∃ h' back, Hasher.update h s = ok (h', back) ∧ HS CS (back h') key flags (l ++ s.val) := by
  obtain ⟨a, r, st, rfl, hr0, _, rfl, hz, hc, hm, hst⟩ := H
  obtain ⟨hr, -, hf⟩ := hs.bound hc
  obtain ⟨n, hn, en⟩ := hs.len hc
  have hla : (a ++ r).length = a.length + r.length := List.length_append
  unfold Hasher.update
  rw [ite_eq_right (by simp [hz])]
  simp only [ bind_tc_ok, bind_ok, is_empty,
    decide_eq_true_eq]
  by_cases hse : s.val = []
  · rw [ite_eq_left hse]
    exact ⟨_, fun x => x, rfl, a, r, st, by simp [hse], hr0, by rw [hse]; simp at hb ⊢; omega, rfl, hz, hc, hm, hst⟩
  rw [ite_eq_right hse]
  have hs0 : 0 < s.val.length := List.length_pos_iff.2 hse
  simp only [hn, bind_tc_ok, bind_ok]
  by_cases hr1 : r = []
  · obtain rfl := hr0 hr1
    subst hr1
    rw [ite_eq_right (by simp at en; scalar_tac)]
    obtain ⟨s', i', l', e1, H', c1, c2, c3⟩ := h1 (l := []) s ⟨rfl, hz, hc, st, hm, hst⟩ hse
      (by simp)
    obtain ⟨cs, e2, H2⟩ := H'.last hs i' c1 c2 (by rw [c3]; simp)
    exact ⟨_, fun x => x, bind_eq e1 ((ite_eq_right c1).trans (bind_eq e2 rfl)),
      by rw [c3] at H2; exact H2⟩
  have hr2 : 0 < r.length := List.length_pos_iff.2 hr1
  rw [ite_eq_left (by scalar_tac)]
  obtain ⟨w, e1, ew⟩ := exists_of_spec
    (Usize.sub_spec (x := CHUNK_LEN) (y := n) (by simp [global_simps]; omega))
  replace ew : w.val = 1024 - r.length := by simp [global_simps] at ew; omega
  have et : (core.cmp.impls.OrdUsize.min w (Slice.len s)).val = min w.val s.val.length := by
    rw [min_usize]; rfl
  obtain ⟨p, e2, ep⟩ := upto (core.cmp.impls.OrdUsize.min w (Slice.len s)) s (by omega)
  obtain ⟨q, e3, eq⟩ := onward (core.cmp.impls.OrdUsize.min w (Slice.len s)) s (by omega)
  have hpq : p.val ++ q.val = s.val := by rw [ep, eq, List.take_append_drop]
  have hpl : p.val.length = min w.val s.val.length := by rw [ep, List.length_take]; omega
  have hsl : s.val.length = p.val.length + q.val.length := by rw [← hpq, List.length_append]
  obtain ⟨cs, e4, hcs⟩ := hs.update p hc (by omega)
  have hct := (hs.bound hcs).2.1
  have happ : (a ++ (r ++ p.val)).length = a.length + (r.length + p.val.length) := by simp
  simp only [lift, e1, e2, e3, e4, bind_tc_ok, bind_ok, is_empty, decide_eq_true_eq]
  by_cases hq : q.val = []
  · rw [ite_eq_left hq]
    rw [hq, List.append_nil] at hpq
    exact ⟨_, fun x => x, rfl, a, r ++ p.val, st, by rw [hpq, List.append_assoc], by simp [hr1],
      by rw [List.length_append]; omega, rfl, hz, by simpa only [hct] using hcs, hm,
      by simpa only [hct] using hst⟩
  rw [ite_eq_right hq]
  have hq0 : 0 < q.val.length := List.length_pos_iff.2 hq
  obtain ⟨o, cv, nc, m, cv', b, m', cs1, f1, f2, f3, f4, f5, f6, f7, H'⟩ :=
    chunk hp ht hs isMerge_chunk (s := { h with chunk_state := cs }) (flags := flags) (a := a)
      (st := st) (r := r ++ p.val) (by rw [List.length_append]; omega) (by omega) hz
      (by simpa only [hct] using hcs) hm (by simpa only [hct] using hst)
  have hfin : a ++ (r ++ p.val) ++ q.val = a ++ r ++ s.val := by simp [← hpq]
  obtain ⟨s', i', l', g1, H1, c1, c2, c3⟩ := h0 q H' hq
    (by rw [hfin, List.length_append]; omega)
  obtain ⟨cs2, g2, H2⟩ := H1.last hs i' c1 c2 (by rw [c3, hfin, List.length_append]; omega)
  exact ⟨_, fun x => x, bind_eq f1 <| bind_eq f2 <| bind_eq f3 <| bind_eq f4 <|
    bind_eq (bind_eq f5 f6) <| bind_eq f7 <| bind_eq g1 <|
    (ite_eq_right c1).trans (bind_eq g2 rfl), by rw [c3, hfin] at H2; exact H2⟩

end Blake3.Stream

namespace Blake3
open Blake3.StreamCore Blake3.Stream

theorem streamSpec (hp : ParentSpec) (hs : ∃ CS, ChunkStateSpec CS)
    (ht : TreeSpec) (ho : OneShot) : ∃ HS, StreamSpec HS := by
  obtain ⟨CS, hs⟩ := hs
  exact ⟨HS CS, new hs, fun s H hb => update hp ht hs (isLoop0 hp ht ho hs) (isLoop1 hp ht ho hs)
    s H hb, finalize hp ht hs⟩

end Blake3
