import CommonwareCryptographyBlake3.Kernel4Ops

/-! # The words of a block and the message schedule of the model

What `words`, `permute` and the loop of `compress` return, as equations.
Checked; nothing here is trusted. -/

set_option maxHeartbeats 1000000

namespace Blake3.Kernel4Model
open Aeneas Aeneas.Std Result WP
open commonware_cryptography_blake3
open Kernel4Ops

theorem addu (x : Usize) (y : Usize) (h : x.val + y.val < 100000) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val :=
  of_spec (Usize.add_spec (by scalar_tac))

theorem set_get {α : Type} [Inhabited α] {n : Usize} (v : Array α n) (i : Usize) (x : α) (j : Nat)
    (hi : i.val < n.val) : (v.set i x).val[j]! = if j = i.val then x else v.val[j]! := by
  have h1 : i.val < v.val.length := by simpa using hi
  rw [Array.set_val_eq]
  by_cases e : j = i.val
  · subst e; rw [ite_eq_left rfl, getElem!_pos _ _ (by simpa using h1), List.getElem_set_self]
  · rw [ite_eq_right e]; simp [Ne.symm e]

/-- Where a word of the next message comes from. -/
def perm : List Nat := [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

theorem perm_index (i : Usize) (h : i.val < 16) :
    ∃ p : Usize, Array.index_usize lawful.environment.model.PERMUTATION i = ok p ∧
      p.val = perm[i.val]! ∧ p.val < 16 := by
  refine ⟨_, index_eq _ i h, ?_⟩
  unfold lawful.environment.model.PERMUTATION
  generalize i.val = k at h
  interval_cases k <;> exact ⟨rfl, by decide⟩

theorem permute_loop (m : Array U32 16#usize) : ∀ (k : Nat) (i : Usize) (nx : Array U32 16#usize),
    16 - i.val = k → i.val ≤ 16 → ∃ m' : Array U32 16#usize,
      lawful.environment.model.permute_loop m nx i = ok m' ∧
      ∀ j < 16, m'.val[j]! = if j < i.val then nx.val[j]! else m.val[perm[j]!]! := by
  intro k
  induction k with
  | zero =>
    intro i nx hk hi
    refine ⟨nx, ?_, fun j hj => by rw [ite_eq_left (by omega)]⟩
    rw [lawful.environment.model.permute_loop.eq_1, ite_eq_right (by scalar_tac)]
  | succ k ih =>
    intro i nx hk hi
    obtain ⟨p, hp, hp', hl⟩ := perm_index i (by omega)
    obtain ⟨i', h1, h1'⟩ := addu i 1#usize (by show _ + 1 < _; omega)
    have h1' : i'.val = i.val + 1 := h1'
    obtain ⟨m', h2, h3⟩ := ih i' (nx.set i m.val[p.val]!) (by omega) (by omega)
    refine ⟨m', ?_, fun j hj => ?_⟩
    · rw [lawful.environment.model.permute_loop.eq_1, ite_eq_left (by scalar_tac), hp, Aeneas.Std.bind_ok,
        index_eq m p hl, Aeneas.Std.bind_ok, update_eq nx i _ (by show _ < 16; omega), Aeneas.Std.bind_ok,
        h1, Aeneas.Std.bind_ok, h2]
    · rw [h3 j hj, set_get _ _ _ _ (by show _ < 16; omega), h1']
      rcases Nat.lt_trichotomy j i.val with h | h | h
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]
      · subst h; rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_right (by omega), hp']
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem permute (m : Array U32 16#usize) : ∃ m' : Array U32 16#usize,
    lawful.environment.model.permute m = ok m' ∧ ∀ j < 16, m'.val[j]! = m.val[perm[j]!]! := by
  obtain ⟨m', h, h'⟩ := permute_loop m 16 0#usize (Array.repeat 16#usize 0#u32) rfl (by decide)
  exact ⟨m', h, fun j hj => by rw [h' j hj, ite_eq_right (by show ¬ j < 0; omega)]⟩

/-- One round of the loop of `compress`. -/
theorem step (m v : Array U32 16#usize) (i : I32) (h0 : 0 ≤ i.val) (h : i.val < 7) :
    ∃ i' : I32, i'.val = i.val + 1 ∧ lawful.environment.model.compress_loop m v i = (do
      let m1 ← lawful.environment.model.permute m
      let v1 ← lawful.environment.model.round v m1
      lawful.environment.model.compress_loop m1 v1 i') := by
  obtain ⟨i', h1, h1'⟩ := of_spec (I32.add_spec (x := i) (y := 1#i32) (by scalar_tac) (by scalar_tac))
  refine ⟨i', h1', ?_⟩
  rw [lawful.environment.model.compress_loop.eq_1, ite_eq_left (by scalar_tac), h1]
  simp only [Aeneas.Std.bind_ok]

theorem stop (m v : Array U32 16#usize) (i : I32) (h : i.val = 7) :
    lawful.environment.model.compress_loop m v i = ok v := by
  rw [lawful.environment.model.compress_loop.eq_1, ite_eq_right (by scalar_tac)]

theorem words_loop0 (s : Slice U8) (hs : s.val.length = 64) :
    ∀ (k : Nat) (i : Usize) (b : Array U8 64#usize), 64 - i.val = k → i.val ≤ 64 →
      ∃ b' : Array U8 64#usize, lawful.environment.model.words_loop0 s b i = ok b' ∧
      ∀ j < 64, b'.val[j]! = if j < i.val then b.val[j]! else s.val[j]! := by
  have hlen : (Slice.len s).val = 64 := by simpa using hs
  intro k
  induction k with
  | zero =>
    intro i b hk hi
    refine ⟨b, ?_, fun j hj => by rw [ite_eq_left (by omega)]⟩
    rw [lawful.environment.model.words_loop0.eq_1]
    rw [ite_eq_right (by rw [UScalar.lt_equiv]; omega)]
  | succ k ih =>
    intro i b hk hi
    obtain ⟨i', h1, h1'⟩ := addu i 1#usize (by show _ + 1 < _; omega)
    have h1' : i'.val = i.val + 1 := h1'
    obtain ⟨m', h2, h3⟩ := ih i' (b.set i s.val[i.val]!) (by omega) (by omega)
    refine ⟨m', ?_, fun j hj => ?_⟩
    · rw [lawful.environment.model.words_loop0.eq_1]
      rw [ite_eq_left (by rw [UScalar.lt_equiv]; omega), sindex_eq s i (by omega), Aeneas.Std.bind_ok,
        update_eq b i _ (by show _ < 64; omega), Aeneas.Std.bind_ok, h1, Aeneas.Std.bind_ok, h2]
    · rw [h3 j hj, set_get _ _ _ _ (by show _ < 64; omega), h1']
      rcases Nat.lt_trichotomy j i.val with h | h | h
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]
      · subst h; rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem words_loop1 (b : Array U8 64#usize) :
    ∀ (k : Nat) (i : Usize) (w : Array U32 16#usize), 16 - i.val = k → i.val ≤ 16 →
      ∃ w' : Array U32 16#usize, lawful.environment.model.words_loop1 b w i = ok w' ∧
      ∀ j < 16, w'.val[j]! = if j < i.val then w.val[j]! else le4 b.val (4 * j) := by
  intro k
  induction k with
  | zero =>
    intro i w hk hi
    refine ⟨w, ?_, fun j hj => by rw [ite_eq_left (by omega)]⟩
    rw [lawful.environment.model.words_loop1.eq_1, ite_eq_right (by scalar_tac)]
  | succ k ih =>
    intro i w hk hi
    obtain ⟨i', h1, h1'⟩ := addu i 1#usize (by show _ + 1 < _; omega)
    have h1' : i'.val = i.val + 1 := h1'
    obtain ⟨p, hp, hp'⟩ := of_spec (Usize.mul_spec (x := 4#usize) (y := i) (by scalar_tac))
    have hp' : p.val = 4 * i.val := hp'
    obtain ⟨p1, e1, e1'⟩ := addu p 1#usize (by show _ + 1 < _; omega)
    obtain ⟨p2, e2, e2'⟩ := addu p 2#usize (by show _ + 2 < _; omega)
    obtain ⟨p3, e3, e3'⟩ := addu p 3#usize (by show _ + 3 < _; omega)
    have e1' : p1.val = 4 * i.val + 1 := by rw [e1', hp']; rfl
    have e2' : p2.val = 4 * i.val + 2 := by rw [e2', hp']; rfl
    have e3' : p3.val = 4 * i.val + 3 := by rw [e3', hp']; rfl
    obtain ⟨m', h2, h3⟩ := ih i' (w.set i (le4 b.val (4 * i.val))) (by omega) (by omega)
    refine ⟨m', ?_, fun j hj => ?_⟩
    · rw [lawful.environment.model.words_loop1.eq_1, ite_eq_left (by scalar_tac), hp, Aeneas.Std.bind_ok,
        index_eq b p (by show _ < 64; omega), Aeneas.Std.bind_ok, e1, Aeneas.Std.bind_ok,
        index_eq b p1 (by show _ < 64; omega), Aeneas.Std.bind_ok, e2, Aeneas.Std.bind_ok,
        index_eq b p2 (by show _ < 64; omega), Aeneas.Std.bind_ok, e3, Aeneas.Std.bind_ok,
        index_eq b p3 (by show _ < 64; omega), Aeneas.Std.bind_ok, hp', e1', e2', e3']
      simp only [lift, Aeneas.Std.bind_ok]
      rw [update_eq w i _ (by show _ < 16; omega), Aeneas.Std.bind_ok, h1, Aeneas.Std.bind_ok]
      exact h2
    · rw [h3 j hj, set_get _ _ _ _ (by show _ < 16; omega), h1']
      rcases Nat.lt_trichotomy j i.val with h | h | h
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]
      · subst h; rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem words (s : Slice U8) (hs : s.val.length = 64) : ∃ w : Array U32 16#usize,
    lawful.environment.model.words s = ok w ∧ ∀ j < 16, w.val[j]! = le4 s.val (4 * j) := by
  obtain ⟨b, h1, h2⟩ := words_loop0 s hs 64 0#usize (Array.repeat 64#usize 0#u8) rfl (by decide)
  obtain ⟨w, h3, h4⟩ := words_loop1 b 16 0#usize (Array.repeat 16#usize 0#u32) rfl (by decide)
  have h2 : ∀ j < 64, b.val[j]! = s.val[j]! := fun j hj => by
    rw [h2 j hj, ite_eq_right (by show ¬ j < 0; omega)]
  refine ⟨w, ?_, fun j hj => ?_⟩
  · show Aeneas.Std.bind (lawful.environment.model.words_loop0 s _ _) _ = _
    rw [h1, Aeneas.Std.bind_ok, h3]
  · rw [h4 j hj, ite_eq_right (by show ¬ j < 0; omega)]
    unfold le4
    rw [h2 _ (by omega), h2 _ (by omega), h2 _ (by omega), h2 _ (by omega)]

end Blake3.Kernel4Model
