import CommonwareCryptographyBlake3.Spec

/-! # Stacks of complete subtrees

A list of chaining values, last subtree first, holds the values of adjacent complete subtrees of a
message, whose sizes are the binary digits of its number of chunks. How a stack changes when a
subtree is pushed or merged, how long it is, and that folding it from the last subtree to the first
gives the value of the tree of the model. Checked; nothing here is trusted. -/

namespace Blake3.Stack
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3

/-- The counter `n`. -/
def u64 (n : Nat) : U64 := ⟨BitVec.ofNat _ n⟩

theorem u64_val {n : Nat} (h : n ≤ U64.max) : (u64 n).val = n := by
  have : n < 2 ^ 64 := by scalar_tac
  simp only [u64, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt this

theorem eq_u64 {x : U64} {n : Nat} (h : x.val = n) : x = u64 n := by
  have : n ≤ U64.max := by scalar_tac
  exact UScalar.eq_of_val_eq (by rw [u64_val this, h])

/-- The value of the subtree of the bytes `l`, whose first chunk is chunk number `c`. -/
noncomputable def V (key : Key) (flags : U32) (c : Nat) (l : List U8) (root : U32) : Cv :=
  treeV key l (u64 c) flags root

/-- The stack holds, last subtree first, the values of the subtrees of `l`. -/
def Stk (key : Key) (flags : U32) (c : Nat) : List Cv → List U8 → Prop
  | [], l => l = []
  | v :: st, l => ∃ k a b, l = a ++ b ∧ b.length = 2 ^ k * 1024 ∧ 2 ^ (k + 1) * 1024 ∣ a.length ∧
      v = V key flags (c + a.length / 1024) b 0#u32 ∧ Stk key flags c st a

variable {key : Key} {flags : U32} {c : Nat}

theorem pow_dvd {i j : Nat} (h : i ≤ j) : 2 ^ i * 1024 ∣ 2 ^ j * 1024 :=
  Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 h) _

theorem Stk.nil_iff {st l} (h : Stk key flags c st l) : st = [] ↔ l = [] := by
  cases st with
  | nil => simpa [Stk] using h
  | cons v st =>
    obtain ⟨k, a, b, rfl, hb, -⟩ := h
    have : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have : b ≠ [] := by rintro rfl; simp at hb
    simp [this]

/-- The last subtree is at least as large as any power of two that divides the number of chunks. -/
theorem top_ge {K k x n : Nat} (h : 2 ^ K * 1024 ∣ x + 2 ^ k * 1024)
    (hx : 2 ^ (k + 1) * 1024 ∣ x) (_hn : n = x) : K ≤ k := by
  by_contra hc
  have h1 : 2 ^ (k + 1) * 1024 ∣ x + 2 ^ k * 1024 := Nat.dvd_trans (pow_dvd (by omega)) h
  have h2 := (Nat.dvd_add_right hx).mp h1
  have := Nat.le_of_dvd (by have : 0 < 2 ^ k := Nat.pow_pos (by omega)
                            omega) h2
  rw [Nat.pow_succ] at this
  have : 0 < 2 ^ k := Nat.pow_pos (by omega)
  omega

theorem arith {X Y P Q d n : Nat} (h1 : (X + Y - 2 * P) * 1024 ≤ n) (h9 : P = Q + d)
    (h11 : d * 1 ≤ Y) : (X - Q) * 1024 ≤ n + P * 1024 := by
  have h : X - Q ≤ (X + Y - 2 * P) + P := by omega
  have := Nat.mul_le_mul_right 1024 h
  rw [Nat.add_mul] at this
  exact Nat.le_trans this (Nat.add_le_add_right h1 _)

/-- A stack of `n` subtrees has at least `2 ^ n - 1` chunks. -/
theorem Stk.size {st l} (h : Stk key flags c st l) :
    ∀ K, 2 ^ K * 1024 ∣ l.length → (2 ^ (K + st.length) - 2 ^ K) * 1024 ≤ l.length := by
  induction st generalizing l with
  | nil => intro K _; simp
  | cons v st ih =>
    intro K hK
    obtain ⟨k, a, b, rfl, hb, hd, -, hs⟩ := h
    have hk : K ≤ k := top_ge (by simpa [hb] using hK) hd rfl
    have h1 := ih hs (k + 1) hd
    have h2 : 2 ^ K * 2 ^ (st.length + 1) ≤ 2 ^ k * 2 ^ (st.length + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hk)
    have h3 : 2 ^ (k + 1 + st.length) = 2 ^ k * 2 ^ (st.length + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h4 : 2 ^ (K + (st.length + 1)) = 2 ^ K * 2 ^ (st.length + 1) := Nat.pow_add ..
    have h5 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have h6 : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have h7 : 2 ^ (st.length + 1) = 2 * 2 ^ st.length := by rw [Nat.pow_succ]; omega
    have h8 : 0 < 2 ^ st.length := Nat.pow_pos (by omega)
    have h9 : ∃ d, 2 ^ k = 2 ^ K + d := ⟨2 ^ k - 2 ^ K, by omega⟩
    obtain ⟨d, h9⟩ := h9
    have h10 : 2 ^ k * 2 ^ (st.length + 1) = 2 ^ K * 2 ^ (st.length + 1) + d * 2 ^ (st.length + 1) := by
      rw [h9, Nat.add_mul]
    have h11 : d * 1 ≤ d * 2 ^ (st.length + 1) := Nat.mul_le_mul_left _ (by omega)
    have h12 : (a ++ b).length = a.length + 2 ^ k * 1024 := by simp [hb]
    rw [h12, List.length_cons, h4]
    rw [h3, h5] at h1
    rw [h10] at h1
    exact arith h1 h9 h11

/-- The number of subtrees, for a number of chunks below `2 ^ n`. -/
theorem Stk.length_le {st l} (h : Stk key flags c st l) (n : Nat) (hl : l.length < 2 ^ n * 1024) :
    st.length ≤ n := by
  by_contra hc
  cases st with
  | nil => simp at hc
  | cons v st =>
    have h' := h
    obtain ⟨k, a, b, rfl, hb, hd, -, hs⟩ := h
    have h0 : 2 ^ 0 * 1024 ∣ (a ++ b).length := by
      simp only [List.length_append, hb]
      exact Nat.dvd_add (Nat.dvd_trans (pow_dvd (by omega)) hd) (pow_dvd (by omega))
    have h1 := h'.size 0 h0
    have h2 : 2 ^ (n + 1) ≤ 2 ^ (0 + (v :: st).length) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 0 < 2 ^ n := Nat.pow_pos (by omega)
    rw [Nat.pow_succ] at h2
    omega

/-- A subtree that is smaller than all others goes on the stack. -/
theorem Stk.push {st a b} (h : Stk key flags c st a) (k : Nat) (hb : b.length = 2 ^ k * 1024)
    (ha : 2 ^ (k + 1) * 1024 ∣ a.length) :
    Stk key flags c (V key flags (c + a.length / 1024) b 0#u32 :: st) (a ++ b) :=
  ⟨k, a, b, rfl, hb, ha, rfl, h⟩

/-- The value of two subtrees from those of its halves. The right one can be incomplete. -/
theorem V_node (ht : TreeSpec) (a l r : List U8) (root : U32) (k : Nat)
    (hl : l.length = 2 ^ k * 1024) (hr : 0 < r.length) (hr' : r.length ≤ 2 ^ k * 1024)
    (hu : (l ++ r).length ≤ Usize.max) (ha : 1024 ∣ a.length)
    (hc : c + (a ++ (l ++ r)).length / 1024 + 1 ≤ U64.max) :
    V key flags (c + a.length / 1024) (l ++ r) root =
      parentV key (V key flags (c + a.length / 1024) l 0#u32)
        (V key flags (c + (a ++ l).length / 1024) r 0#u32) flags root := by
  simp only [List.length_append] at hc hu ⊢
  have h1 : (u64 (c + a.length / 1024)).val = c + a.length / 1024 := u64_val (by omega)
  have h2 : (u64 (c + (a.length + l.length) / 1024)).val = c + (a.length + l.length) / 1024 :=
    u64_val (by omega)
  exact ht.node key l r _ _ flags root k hl hr hr' (by simpa using hu) (by omega)
    (by simp only [List.length_append]; omega)

/-- The last subtree of a stack merges with an incomplete subtree `b` to its right that is not
larger. Here `2 ^ K` chunks, at least the size of `b`, divide the bytes before `b`. -/
theorem Stk.merge (ht : TreeSpec) {v st a b} (h : Stk key flags c (v :: st) a) (root : U32) (K : Nat)
    (hK : 2 ^ K * 1024 ∣ a.length) (hb : 0 < b.length) (hb' : b.length ≤ 2 ^ K * 1024)
    (hu : (a ++ b).length ≤ Usize.max) (hc : c + (a ++ b).length / 1024 + 1 ≤ U64.max) :
    ∃ k a' s, a = a' ++ s ∧ K ≤ k ∧ s.length = 2 ^ k * 1024 ∧ 2 ^ (k + 1) * 1024 ∣ a'.length ∧
      Stk key flags c st a' ∧
      parentV key v (V key flags (c + a.length / 1024) b 0#u32) flags root =
        V key flags (c + a'.length / 1024) (s ++ b) root := by
  obtain ⟨k, a', s, rfl, hs, hd, rfl, h'⟩ := h
  have hk : K ≤ k := top_ge (by simpa [hs] using hK) hd rfl
  have hp : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  refine ⟨k, a', s, rfl, hk, hs, hd, h', ?_⟩
  have hb2 : b.length ≤ 2 ^ k * 1024 := Nat.le_trans hb' (Nat.mul_le_mul_right _ hp)
  rw [V_node ht a' s b root k hs hb hb2 (by clear hd hK; simp only [List.length_append] at hu ⊢; omega)
    (Nat.dvd_trans (Dvd.intro_left _ rfl) hd) (by simpa using hc)]

/-- The fold of a stack into the subtree to its right. The root flag goes to the last node. -/
noncomputable def foldV (key : Key) (flags root : U32) : List Cv → Cv → Cv
  | [], r => r
  | v :: st, r => foldV key flags root st (parentV key v r flags (if st = [] then root else 0#u32))

theorem foldV_eq (ht : TreeSpec) (root : U32) : ∀ {st : List Cv} {a b : List U8},
    Stk key flags c st a → ∀ K : Nat, 2 ^ K * 1024 ∣ a.length → 0 < b.length →
    b.length ≤ 2 ^ K * 1024 → (a ++ b).length ≤ Usize.max →
    c + (a ++ b).length / 1024 + 1 ≤ U64.max →
    foldV key flags root st (V key flags (c + a.length / 1024) b (if st = [] then root else 0#u32)) =
      V key flags c (a ++ b) root := by
  intro st
  induction st with
  | nil => intro a b h K _ _ _ _ _; obtain rfl : a = [] := h; simp [foldV]
  | cons v st ih =>
    intro a b h K hK hb hb' hu hc
    obtain ⟨k, a', s, rfl, hk, hs, hd, h', hv⟩ := h.merge ht (if st = [] then root else 0#u32) K hK hb hb' hu hc
    have hp : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hp' : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
    simp only [foldV, reduceCtorEq, ite_false, hv]
    rw [ih h' (k + 1) hd (by simp; omega) (by simp only [List.length_append]; omega)
      (by simpa using hu) (by simpa using hc), List.append_assoc]

end Blake3.Stack
