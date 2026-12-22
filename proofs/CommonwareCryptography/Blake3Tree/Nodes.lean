import CommonwareCryptography.Blake3Tree.Range

/-! # `reduce` computes the digest from nodes that tile the message

A node that starts a subtree of the message is that subtree or lies in its left child, as it is
aligned and its size is a power of two. So `reduce` never meets a node that is larger than the
subtree it wants, whichever ranges the nodes come from. Checked; nothing here is trusted. -/

set_option maxRecDepth 8192

namespace Blake3Tree.TreeNodes
open Aeneas Aeneas.Std Result
open commonware_cryptography commonware_cryptography.blake3.tree.formal.environment
open Aeneas.Std.core.iter.traits.iterator (Iterator)
open core.iter.adapters.peekable (Peekable)

/-! ## Peeking -/

noncomputable abbrev closure {I : Type} (inst : Iterator I Node) :=
  blake3.tree.reduce.closure.Insts.CoreOpsFunctionFnOnceTupleShared1PairUsizeArrayU832Bool Ref inst

theorem next_some {I T : Type} {inst : Iterator I T} {p : Peekable I T} {x : T} {l : List T}
    (h : PeekYields inst p (x :: l)) :
    ∃ it, Peekable.Insts.CoreIterTraitsIteratorIterator.next inst p = ok (some x, ⟨it, none⟩) ∧
      Iterator.Yields inst it l := by
  cases h with
  | none it _ h =>
    cases h with
    | cons _ it' _ _ hn hl =>
      exact ⟨it', by simp [Peekable.Insts.CoreIterTraitsIteratorIterator.next, hn], hl⟩
  | some it _ _ h =>
    exact ⟨it, by simp [Peekable.Insts.CoreIterTraitsIteratorIterator.next], h⟩

/-- A node of the size that `reduce` wants is taken. -/
theorem next_if_eq {I : Type} {inst : Iterator I Node} {p : Peekable I Node} {n : Usize} {v : Cv}
    {l : List Node} (h : PeekYields inst p ((n, v) :: l)) :
    ∃ p', Peekable.next_if inst (closure inst) p n = ok (some (n, v), p') ∧ PeekYields inst p' l := by
  obtain ⟨it, hn, hl⟩ := next_some h
  refine ⟨⟨it, none⟩, ?_, .none it l hl⟩
  simp [Peekable.next_if, hn, massert,
    blake3.tree.reduce.closure.Insts.CoreOpsFunctionFnOnceTupleShared1PairUsizeArrayU832Bool.call_once]

/-- Any other stays. -/
theorem next_if_ne {I : Type} {inst : Iterator I Node} {p : Peekable I Node} {n c : Usize} {v : Cv}
    {l : List Node} (h : PeekYields inst p ((c, v) :: l)) (hc : c.val ≠ n.val) :
    ∃ p', Peekable.next_if inst (closure inst) p n = ok (none, p') ∧
      PeekYields inst p' ((c, v) :: l) := by
  obtain ⟨it, hn, hl⟩ := next_some h
  have hc' : ¬ c = n := fun h => hc (h ▸ rfl)
  refine ⟨⟨it, some (some (c, v))⟩, ?_, .some it _ l hl⟩
  simp [Peekable.next_if, hn, massert, hc',
    blake3.tree.reduce.closure.Insts.CoreOpsFunctionFnOnceTupleShared1PairUsizeArrayU832Bool.call_once]

/-! ## Sizes -/

/-- The size of the left subtree, as `reduce` computes it. -/
theorem left_len (n : Usize) (h : 2 ≤ n.val) :
    ∃ (r : Usize) (j : Nat), (∃ (d : Usize) (g : U32), n - 1#usize = ok d ∧
      core.num.Usize.ilog2 d = ok g ∧ 1#usize <<< g = ok r) ∧ r.val = 2 ^ j ∧ 2 ^ j < n.val ∧
      n.val ≤ 2 ^ (j + 1) := by
  obtain ⟨d, hd, hd'⟩ := of_spec (Usize.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
  have hd' : d.val = n.val - 1 := by scalar_tac
  obtain ⟨g, hg, hg'⟩ := TreeRange.ilog2_eq d (by omega)
  have hgl := TreeRange.log2_lt d (by omega)
  obtain ⟨r, hr, hr'⟩ := TreeRange.shl_eq g (by omega)
  refine ⟨r, Nat.log2 d.val, ⟨d, g, hd, hg, hr⟩, by rw [hr', hg'], ?_, ?_⟩
  · have := Nat.log2_self_le (n := d.val) (by omega)
    omega
  · have := Nat.lt_log2_self (n := d.val)
    omega

/-- The bytes of the `n` chunks from chunk `a`. -/
def seg (m : List U8) (a n : Nat) : List U8 := (m.drop (a * 1024)).take (n * 1024)

theorem seg_split (m : List U8) (a x y : Nat) : seg m a (x + y) = seg m a x ++ seg m (a + x) y := by
  unfold seg
  rw [Nat.add_mul, List.take_add, List.drop_drop, Nat.add_mul]

theorem seg_length (m : List U8) (a n : Nat) :
    (seg m a n).length = min (n * 1024) (m.length - a * 1024) := by simp [seg]

theorem merge_eq (l r : Cv) (root : Bool) :
    Ref.merge l r root = ok (parentV l r (if root then 8#u32 else 0#u32)) := by
  show backend.Reference.Insts.Commonware_cryptographyBlake3TreeBackend.merge l r root = _
  unfold backend.Reference.Insts.Commonware_cryptographyBlake3TreeBackend.merge
  cases root
  · simp only [Bool.false_eq_true, ite_false, bind_ok, TreeModel.parent_eq]
  · simp only [ite_true, bind_ok, model.ROOT, TreeModel.parent_eq]

/-- The first node is aligned and fits. -/
theorem head {m : List U8} {a b : Nat} {l : List Node} (h : Tiles m a b l) :
    ∀ x ∈ l.head?, ∃ k, x.1.val = 2 ^ k ∧ 2 ^ k ∣ a ∧ a + 2 ^ k + (l.length - 1) ≤ b := by
  cases h with
  | nil => simp
  | cons _ _ k c t h1 h2 h3 h4 =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
    have := h4.length_le
    exact ⟨k, h1, h2, by simp only [List.length_cons]; omega⟩

/-! ## The reduction -/

/-- What `reduce` returns for the `n` chunks from chunk `a`, if they are a subtree. -/
def Sub {I : Type} (inst : Iterator I Node) (m : List U8) (n : Nat) : Prop :=
  ∀ (a J : Nat) (p : Peekable I Node) (l : List Node) (c : Usize), c.val = n → 0 < n →
    2 ^ J ∣ a → n ≤ 2 ^ J → (n = 2 ^ J ∨ a + n = chunks m) → a + n ≤ chunks m →
    PeekYields inst p l → Tiles m a (chunks m) l → (∀ x ∈ l.head?, x.1.val ≤ n) →
    ∃ p' l', blake3.tree.reduce Ref inst p c false = ok (treeV (seg m a n) a 0#u32, p') ∧
      PeekYields inst p' l' ∧ Tiles m (a + n) (chunks m) l'

/-- The case where `reduce` finds a smaller node, and merges the two children. -/
theorem split {I : Type} (inst : Iterator I Node) (m : List U8) (hm : m.length ≤ Usize.max) (n : Nat)
    (ih : ∀ n' < n, Sub inst m n') (root : Bool) (a J : Nat) (p : Peekable I Node) (l : List Node)
    (c : Usize) (hc : c.val = n) (hn : 0 < n) (hJ : 2 ^ J ∣ a) (hnJ : n ≤ 2 ^ J)
    (hor : n = 2 ^ J ∨ a + n = chunks m) (hle : a + n ≤ chunks m) (hp : PeekYields inst p l)
    (hl : Tiles m a (chunks m) l) (hh : ∀ x ∈ l.head?, x.1.val < n) :
    ∃ p' l', blake3.tree.reduce Ref inst p c root =
        ok (treeV (seg m a n) a (if root then 8#u32 else 0#u32), p') ∧
      PeekYields inst p' l' ∧ Tiles m (a + n) (chunks m) l' := by
  have hu := TreeModel.usize_u64
  have hl0 := hl
  cases hl with
  | nil => omega
  | cons _ _ k c0 t hk1 hk2 hk3 ht =>
  have hlt : c0.val < n := hh (c0, subtreeV m a (2 ^ k)) (by simp)
  rw [hk1] at hlt
  have hpk : 0 < 2 ^ k := Nat.pow_pos (by omega)
  obtain ⟨r, j, hr, hrj, h1, h2⟩ := left_len c (by omega)
  rw [hc] at h1 h2
  have hpj : 0 < 2 ^ j := Nat.pow_pos (by omega)
  have hsj : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ ..
  have hkj : k ≤ j := by
    have : 2 ^ k < 2 ^ (j + 1) := by omega
    have := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 this
    omega
  have hjJ : j + 1 ≤ J := by
    have : 2 ^ j < 2 ^ J := by omega
    have := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 this
    omega
  have hdvd : 2 ^ (j + 1) ∣ a := Nat.dvd_trans (Nat.pow_dvd_pow 2 hjJ) hJ
  have hdvd' : 2 ^ j ∣ a := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd
  obtain ⟨p0, e0, y0⟩ := next_if_ne hp (n := c) (by omega)
  -- the left child
  obtain ⟨p1, l1, e1, y1, t1⟩ := ih (2 ^ j) (by omega) a j p0 _ r hrj hpj hdvd' (Nat.le_refl _)
    (.inl rfl) (by omega) y0 hl0 (by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
      rw [hk1]; exact Nat.pow_le_pow_right (by omega) hkj)
  -- the right child
  obtain ⟨d, e2, hd⟩ := of_spec (Usize.sub_spec (x := c) (y := r) (by omega))
  have hd : d.val = n - 2 ^ j := by omega
  have hor' : n - 2 ^ j = 2 ^ j ∨ a + 2 ^ j + (n - 2 ^ j) = chunks m := by
    rcases hor with h | h
    · left
      have : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) hjJ
      omega
    · right; omega
  obtain ⟨p2, l2, e3, y2, t2⟩ := ih (n - 2 ^ j) (by omega) (a + 2 ^ j) j p1 l1 d hd (by omega)
    ((Nat.dvd_add_right hdvd').2 (Nat.dvd_refl _)) (by omega) hor' (by omega) y1 t1 (by
      intro x hx
      obtain ⟨i, hi1, hi2, hi3⟩ := head t1 x hx
      rw [hi1]
      have hij : i ≤ j := by
        by_contra hcon
        have h3 : 2 ^ (j + 1) ∣ a + 2 ^ j := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hi2
        have h4 := Nat.le_of_dvd hpj ((Nat.dvd_add_right hdvd).1 h3)
        omega
      have := Nat.pow_le_pow_right (n := 2) (by omega) hij
      rcases hor' with h | h <;> omega)
  rw [show a + 2 ^ j + (n - 2 ^ j) = a + n by omega] at t2
  refine ⟨p2, l2, ?_, y2, t2⟩
  rw [blake3.tree.reduce.eq_1]
  obtain ⟨d', g, hd', hg, hr⟩ := hr
  simp only [e0, bind_ok, uncurry_apply_pair, hd', hg, hr, e1, e2, e3]
  have hch : (a + n) * 1024 ≤ m.length + 1023 := by
    have : (a + n) * 1024 ≤ chunks m * 1024 := Nat.mul_le_mul_right _ hle
    unfold chunks at this; omega
  have hs := seg_split m a (2 ^ j) (n - 2 ^ j)
  rw [show 2 ^ j + (n - 2 ^ j) = n by omega] at hs
  have hs1 := seg_length m a (2 ^ j)
  have hs2 := seg_length m (a + 2 ^ j) (n - 2 ^ j)
  have hs3 := seg_length m a n
  have h3 : 1024 ≤ U64.max := by scalar_tac
  rw [hs] at hs3 ⊢
  rw [TreeModel.node _ _ a j _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact (congrArg (fun x => Std.bind x fun value => ok (value, p2)) (merge_eq _ _ root)).trans
    (bind_ok _ _)

theorem sub {I : Type} (inst : Iterator I Node) (m : List U8) (hm : m.length ≤ Usize.max) (n : Nat) :
    Sub inst m n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a J p l c hc hn hJ hnJ hor hle hp hl hh
    have hl0 := hl
    cases hl with
    | nil => omega
    | cons _ _ k c0 t hk1 hk2 hk3 ht =>
    have hle0 : c0.val ≤ n := hh (c0, subtreeV m a (2 ^ k)) (by simp)
    by_cases h : c0.val = n
    · obtain rfl : c0 = c := UScalar.eq_of_val_eq (by omega)
      obtain ⟨p', e, y⟩ := next_if_eq hp
      have hkn : 2 ^ k = n := by omega
      refine ⟨p', t, ?_, y, hkn ▸ ht⟩
      rw [blake3.tree.reduce.eq_1]
      simp only [e, bind_ok, uncurry_apply_pair]
      rw [hkn]; rfl
    · exact split inst m hm n ih false a J p _ c hc hn hJ hnJ hor hle hp hl0 (by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
        omega)

end Blake3Tree.TreeNodes

namespace Blake3Tree
open Aeneas Aeneas.Std Result
open TreeNodes

theorem reduce_eq : Reduce := by
  intro I inst p l m n hp hl h2 hm hn
  have hpos : 0 < chunks m := by have := hl.length_le; omega
  obtain ⟨p', l', e, y, t⟩ := split inst m hm (chunks m) (fun n' _ => sub inst m hm n') true 0
    (chunks m) p l n hn hpos (Nat.dvd_zero _) (Nat.le_of_lt Nat.lt_two_pow_self)
    (.inr (by omega)) (by omega) hp hl (by
      intro x hx
      obtain ⟨k, h1, -, h3⟩ := head hl x hx
      omega)
  have hs : seg m 0 (chunks m) = m := by
    unfold seg
    rw [Nat.zero_mul, List.drop_zero, List.take_of_length_le (by unfold chunks; omega)]
  rw [hs] at e
  refine ⟨p', e, ?_⟩
  have := t.length_le
  have hnil : l' = [] := List.length_eq_zero_iff.1 (by omega)
  exact hnil ▸ y

end Blake3Tree
