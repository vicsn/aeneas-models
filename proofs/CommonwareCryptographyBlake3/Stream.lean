import CommonwareCryptographyBlake3.StreamCore

/-! # The incremental hasher

`Hasher::update` cuts its input into the largest aligned subtrees, and any sequence of
updates gives the tree over their concatenation. Checked; nothing here is trusted. -/

namespace Blake3.Stream
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3
open Blake3.StreamCore
set_option linter.unusedSimpArgs false

theorem isMerge_subtree : IsMerge Hasher.add_subtree_loop := fun s cv n => by
  rw [Hasher.add_subtree_loop.eq_1]

/-! ## The loops over subtrees -/

/-- The height that a turn chooses: the largest for which the subtree is aligned and leaves a
byte. -/
theorem size (n : Usize) (ctr : U64) (h : 1024 < n.val) :
    ∃ i rf lg al, n - 1#usize = ok i ∧ i / CHUNK_LEN = ok rf ∧
      core.num.Usize.ilog2 rf = ok lg ∧
      let ht := core.cmp.impls.OrdU32.min lg (core.num.U64.trailing_zeros ctr)
      1#usize <<< ht = ok al ∧ al.val = 2 ^ ht.val ∧ 2 ^ ht.val ∣ ctr.val ∧
      2 ^ ht.val * 1024 < n.val := by
  obtain ⟨i, rf, h1, h2, e2⟩ := full n h
  have hp0 : rf.val ≠ 0 := by omega
  have hlp : 2 ^ rf.val.log2 ≤ rf.val := Nat.log2_self_le hp0
  obtain ⟨lg, h4, e4⟩ := ilog2 hp0
  have em := min_u32 lg (core.num.U64.trailing_zeros ctr)
  rw [e4, tz_u64] at em
  have hle : 2 ^ (core.cmp.impls.OrdU32.min lg (core.num.U64.trailing_zeros ctr)).val ≤ rf.val :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans hlp
  obtain ⟨al, h5, e5⟩ := shl (hle.trans (by scalar_tac))
  exact ⟨i, rf, lg, al, h1, h2, h4, h5, e5,
    (pow_dvd_pow 2 (by omega)).trans (tz_dvd 64 _), by omega⟩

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
    · obtain ⟨i1, rf, lg, al, h1, h2, h3, h4, e1, hd, hl⟩ :=
        size (Slice.len i) s.chunk_state.chunk_counter (by simpa using hlt)
      obtain ⟨sb, r, i', cv, ctr, m, n, cv', a, m', c1, c2, c3, c4, c5, c6, c7, c8, c9, H', h0',
        hlt', e⟩ := turn hp ht ho hs isMerge_subtree H i hb e1 hd (by simpa using hl) rfl
      rw [ite_eq_left (by simp [global_simps]; scalar_tac)]
      obtain ⟨s2, i2, l2, d1, d2, d3, d4, d5⟩ := ih _ hlt' i' rfl H' h0'
        (by rw [List.append_assoc, e]; exact hb)
      refine ⟨s2, i2, l2, ?_, d2, d3, d4, by rw [d5, List.append_assoc, e]⟩
      exact bind_eq h1 <| bind_eq h2 <| bind_eq h3 <| bind_eq rfl <| bind_eq rfl <| bind_eq h4 <|
        bind_eq c1 <| bind_eq c2 <| bind_eq c3 <| bind_eq c4 <| bind_eq rfl <| bind_eq c5 <|
        bind_eq c6 <| bind_eq c7 <| bind_eq (bind_eq c8 c9) d1
    · rw [ite_eq_right (by simp [global_simps]; scalar_tac)]
      exact ⟨s, i, l, rfl, H, h0, by omega, rfl⟩

theorem loop1_eq : @Hasher.update_loop1 = @Hasher.update_loop0 := by
  delta Hasher.update_loop1 Hasher.update_loop0
  rfl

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
    chunk hp ht hs isMerge_subtree (s := { h with chunk_state := cs }) (flags := flags) (a := a)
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
