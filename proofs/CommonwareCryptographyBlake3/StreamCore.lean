import CommonwareCryptographyBlake3.Spec

/-! # The stack of the incremental hasher

The part of the proof about `Hasher` that does not depend on how `update` cuts its input: the
stack holds the chaining values of the subtrees that the binary digits of the chunk count stand
for, adding any aligned subtree keeps this, and the last chunk folded over the stack is the tree.
`Stream.lean` proves `update` with it. Checked; nothing here is trusted. -/

namespace Blake3.StreamCore
open Aeneas Aeneas.Std Result
open commonware_cryptography_blake3
set_option linter.unusedSimpArgs false

/-- A program that satisfies `P` returns a value that satisfies `P`. -/
theorem exists_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = ok x ∧ P x := by
  cases m <;> simp_all

/-- The counter `n`. -/
def u64 (n : Nat) : U64 := ⟨BitVec.ofNat _ n⟩

@[simp] theorem u64_val' (x : U64) : u64 x.val = x := by
  apply UScalar.eq_of_val_eq
  have := x.hBounds
  simp only [u64, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt this

theorem u64_zero : u64 0 = 0#u64 := UScalar.eq_of_val_eq rfl

theorem u64_val {n : Nat} (h : n ≤ U64.max) : (u64 n).val = n := by
  simp only [u64, UScalar.val, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  simp only [U64.max, U64.numBits] at h
  simp only [UScalarTy.numBits] at *
  omega

section Pure
variable (key : Key) (flags : U32)

/-- The chaining value of the subtree over `l` that starts at chunk `n`. -/
noncomputable def tv (l : List U8) (n : Nat) : Cv := treeV key l (u64 n) flags 0#u32

/-- `St h c l st`: `st`, whose first element is the top, holds the values of the subtrees of `l`,
which has `c` times `2 ^ h` chunks: one subtree for each binary digit of `c`. -/
inductive St : Nat → Nat → List U8 → List Cv → Prop
  | nil (h) : St h 0 [] []
  | even {h c l st} : St (h + 1) c l st → St h (2 * c) l st
  | odd {h c l st} (r : List U8) : St (h + 1) c l st → r.length = 2 ^ h * 1024 →
    St h (2 * c + 1) (l ++ r) (tv key flags r (2 * c * 2 ^ h) :: st)

variable {key flags}

theorem St.length {h c l st} (H : St key flags h c l st) : l.length = c * 2 ^ h * 1024 := by
  induction H with
  | nil => simp
  | even _ ih => rw [ih, Nat.pow_succ]; ring
  | odd r _ hr ih => rw [List.length_append, ih, hr, Nat.pow_succ]; ring

theorem St.even_inv {h c l st} (H : St key flags h (2 * c) l st) : St key flags (h + 1) c l st := by
  generalize e : 2 * c = m at H
  cases H with
  | nil => obtain rfl : c = 0 := by omega
           exact .nil _
  | @even _ c' _ _ H => obtain rfl : c = c' := by omega
                        exact H
  | odd => omega

theorem St.odd_inv {h c l st} (H : St key flags h (2 * c + 1) l st) :
    ∃ l' r st', l = l' ++ r ∧ r.length = 2 ^ h * 1024 ∧
      st = tv key flags r (2 * c * 2 ^ h) :: st' ∧ St key flags (h + 1) c l' st' := by
  generalize e : 2 * c + 1 = m at H
  cases H with
  | nil => omega
  | even => omega
  | @odd _ c' l' st' r H hr => obtain rfl : c = c' := by omega
                               exact ⟨l', r, st', rfl, hr, rfl, H⟩

theorem St.zero_inv {h l st} (H : St key flags h 0 l st) : l = [] ∧ st = [] := by
  generalize e : 0 = m at H
  induction H with
  | nil => exact ⟨rfl, rfl⟩
  | even _ ih => exact ih (by omega)
  | odd => omega

theorem St.lift {k h c l st} (H : St key flags h (c * 2 ^ k) l st) :
    St key flags (h + k) c l st := by
  induction k generalizing h with
  | zero => simpa using H
  | succ k ih =>
    have := ih (h := h + 1) (St.even_inv (by rw [Nat.pow_succ] at H; convert H using 1; ring))
    rwa [show h + 1 + k = h + (k + 1) by omega] at this

theorem St.lower {k h c l st} (H : St key flags (h + k) c l st) :
    St key flags h (c * 2 ^ k) l st := by
  induction k generalizing h with
  | zero => simpa using H
  | succ k ih =>
    have := St.even (ih (h := h + 1) (by rwa [show h + 1 + k = h + (k + 1) by omega]))
    rw [Nat.pow_succ]; convert this using 1; ring

theorem St.depth {h c l st} (H : St key flags h c l st) : ∀ k, c < 2 ^ k → st.length ≤ k := by
  induction H with
  | nil => simp
  | even _ ih =>
    intro k hk
    cases k with
    | zero => exact ih 0 (by simp at *; omega)
    | succ k => exact (ih k (by rw [Nat.pow_succ] at hk; omega)).trans (by omega)
  | odd r _ _ ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k => have := ih k (by rw [Nat.pow_succ] at hk; omega)
                simpa using this

/-- A stack to which the subtree over `r`, whose value is `cv`, is to be added. -/
structure Pend (key : Key) (flags : U32) (h c : Nat) (l : List U8) (st : List Cv)
    (r : List U8) (cv : Cv) : Prop where
  st : St key flags h c l st
  len : r.length = 2 ^ h * 1024
  cv : cv = tv key flags r (c * 2 ^ h)

theorem Pend.push {h c l st r cv} (H : Pend key flags h (2 * c) l st r cv) :
    St key flags h (2 * c + 1) (l ++ r) (cv :: st) := by
  rw [H.cv]; exact .odd r H.st.even_inv H.len

theorem max_le : Usize.max ≤ U64.max := by
  have := Usize.bounds_eq; scalar_tac

theorem node (ht : TreeSpec) {a r : List U8} {n h : Nat} (root : U32) (ha : a.length = 2 ^ h * 1024)
    (h0 : 0 < r.length) (hr : r.length ≤ 2 ^ h * 1024)
    (hb : n * 1024 + (a ++ r).length ≤ Usize.max) :
    treeV key (a ++ r) (u64 n) flags root =
      parentV key (tv key flags a n) (tv key flags r (n + 2 ^ h)) flags root := by
  have := max_le
  have hp : 0 < 2 ^ h := by positivity
  have hl : (a ++ r).length = a.length + r.length := List.length_append
  have e1 : (u64 n).val = n := u64_val (by omega)
  have e2 : (u64 (n + 2 ^ h)).val = n + 2 ^ h := u64_val (by omega)
  exact ht.node key a r _ _ flags root h ha h0 hr (by omega) (by omega) (by omega)

theorem Pend.merge (ht : TreeSpec) {h c l st r cv}
    (H : Pend key flags h (2 * c + 1) l st r cv) (hb : (l ++ r).length ≤ Usize.max) :
    ∃ l' r' x st', st = x :: st' ∧ l' ++ r' = l ++ r ∧
      Pend key flags (h + 1) c l' st' r' (parentV key x cv flags 0#u32) := by
  obtain ⟨l', a, st', rfl, ha, rfl, H'⟩ := H.st.odd_inv
  refine ⟨l', a ++ r, _, st', rfl, by simp, H', ?_, ?_⟩
  · rw [List.length_append, ha, H.len, Nat.pow_succ]; ring
  · have hl := H'.length
    have e : c * 2 ^ (h + 1) = 2 * c * 2 ^ h := by rw [Nat.pow_succ]; ring
    rw [H.cv, show tv key flags (a ++ r) (c * 2 ^ (h + 1)) = treeV key (a ++ r) (u64 _) flags 0#u32 from rfl,
      e, node ht (h := h) _ ha (by rw [H.len]; positivity) H.len.le]
    · congr 2; ring
    · rw [← e]
      simp only [List.length_append] at hb ⊢
      omega

end Pure

/-! ## The stack in memory -/

/-- The first `n` elements of `a` are the stack `st`. -/
def Mem (a : Array Cv 54#usize) (n : U8) (st : List Cv) : Prop :=
  n.val = st.length ∧ a.val.take st.length = st.reverse

theorem Mem.le {a n st} (H : Mem a n st) : st.length ≤ 54 := by
  have := congrArg List.length H.2
  have := a.property
  simp at *; omega

theorem Mem.get {a n x st} (H : Mem a n (x :: st)) (i : Usize) (hi : i.val = st.length) :
    Array.index_usize a i = ok x := by
  have h54 := H.le
  have hl := a.property
  have h2 := H.2
  obtain ⟨v, hv, e⟩ := exists_of_spec (Array.index_usize_spec a i (by simp at *; omega))
  have := congrArg (fun l => l[st.length]?) h2
  simp [List.getElem?_take] at this
  rw [hv, e]
  exact congrArg ok (Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (hi ▸ this)))

theorem Mem.tail {a n x st} (H : Mem a n (x :: st)) {n' : U8} (hn : n'.val = st.length) :
    Mem a n' st := by
  refine ⟨hn, ?_⟩
  have := congrArg (List.take st.length) H.2
  simpa [List.take_take] using this

theorem pop {s : Hasher} {x st} (H : Mem s.cv_stack s.cv_stack_len (x :: st)) :
    ∃ n, Hasher.pop_stack s = ok (x, { s with cv_stack_len := n }) ∧ Mem s.cv_stack n st := by
  have h1 := H.1
  obtain ⟨n, hn, e⟩ := exists_of_spec
    (U8.sub_spec (x := s.cv_stack_len) (y := 1#u8) (by simp at *; omega))
  have hn' : n.val = st.length := by simp at *; omega
  refine ⟨n, ?_, H.tail hn'⟩
  unfold Hasher.pop_stack
  simp only [hn, bind_tc_ok, bind_ok, lift]
  rw [H.get _ (by rw [core.convert.num.FromUsizeU8.from_val_eq, hn'])]
  simp

theorem push {s : Hasher} {st} (x : Cv) (H : Mem s.cv_stack s.cv_stack_len st)
    (h : st.length < 54) :
    ∃ a n, Hasher.push_stack s x = ok { s with cv_stack := a, cv_stack_len := n } ∧
      Mem a n (x :: st) := by
  have h1 := H.1
  have hl := s.cv_stack.property
  have hi := core.convert.num.FromUsizeU8.from_val_eq s.cv_stack_len
  obtain ⟨n, hn, e⟩ := exists_of_spec
    (U8.add_spec (x := s.cv_stack_len) (y := 1#u8) (by scalar_tac))
  obtain ⟨a, ha, e'⟩ := exists_of_spec
    (Array.update_spec s.cv_stack (core.convert.num.FromUsizeU8.from s.cv_stack_len) x
      (by simp at *; omega))
  refine ⟨a, n, ?_, ?_, ?_⟩
  · unfold Hasher.push_stack
    simp only [hn, ha, bind_tc_ok, bind_ok, lift]
  · simp at *; omega
  · rw [e', Array.set_val_eq, hi, h1]
    have h2 := H.2
    have : st.length < s.cv_stack.val.length := by simp at *; omega
    rw [List.length_cons, List.take_add_one, List.take_set_of_le (Nat.le_refl _), h2]
    simpa using List.getElem?_set_self this

/-! ## The merge loop -/

/-- What every merge loop of `update` satisfies. -/
def IsMerge (F : Hasher → Cv → U64 → Result (Hasher × Cv)) : Prop := ∀ s cv n, F s cv n = do
  let i ← lift (n &&& 1#u64)
  if i = 0#u64 then
    let (left, s1) ← Hasher.pop_stack s
    let cv1 ← tree.parent_cv left cv s1.key s1.chunk_state.flags
    let n1 ← n >>> 1#i32
    F s1 cv1 n1
  else ok (s, cv)

theorem merge (hp : ParentSpec) (ht : TreeSpec) {F} (hF : IsMerge F) {key flags} (c : Nat) :
    ∀ {h l st r cv} {s : Hasher} {n : U64}, Pend key flags h c l st r cv → s.key = key →
      s.chunk_state.flags = flags → Mem s.cv_stack s.cv_stack_len st → n.val = c + 1 →
      (l ++ r).length ≤ Usize.max →
      ∃ m cv' st', F s cv n = ok ({ s with cv_stack_len := m }, cv') ∧ Mem s.cv_stack m st' ∧
        St key flags h (c + 1) (l ++ r) (cv' :: st') := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro h l st r cv s n H hk hf hm hn hb
    have hand : (n &&& 1#u64).val = (c + 1) % 2 := by
      rw [UScalar.val_and, hn]; simp [Nat.and_one_is_mod]
    rw [hF]
    rcases Nat.even_or_odd' c with ⟨d, rfl | rfl⟩
    · have : ¬ (n &&& 1#u64 = 0#u64) := by
        intro e; rw [e] at hand; simp at hand
      simp only [lift, bind_tc_ok, bind_ok, this, ite_false]
      exact ⟨s.cv_stack_len, cv, st, rfl, hm, H.push⟩
    · have : n &&& 1#u64 = 0#u64 := by
        apply UScalar.eq_of_val_eq; rw [hand]; simp; omega
      obtain ⟨l', r', x, st', rfl, e, H'⟩ := H.merge ht hb
      obtain ⟨m, hpop, hm'⟩ := pop hm
      obtain ⟨n1, hn1, en1, -⟩ := exists_of_spec
        (U64.ShiftRight_IScalar_spec n 1#i32 (by simp) (by simp))
      have en : n1.val = d + 1 := by rw [en1, hn]; simp [Nat.shiftRight_eq_div_pow]; omega
      obtain ⟨m', cv', st'', hF', hm'', H''⟩ := ih d (by omega)
        (s := { s with cv_stack_len := m }) H' hk hf hm' en (e ▸ hb)
      refine ⟨m', cv', st'', ?_, hm'', ?_⟩
      · subst hk hf
        simp only [lift, bind_tc_ok, bind_ok, this, ite_true, hpop, hp.cv, hn1]
        exact hF'
      · rw [← e, show 2 * d + 1 + 1 = 2 * (d + 1) by ring]; exact .even H''

/-- The hasher between two subtrees: no byte is buffered. -/
structure Mid (CS : tree.ChunkState → Key → U64 → U32 → List U8 → Prop) (s : Hasher) (key : Key)
    (flags : U32) (l : List U8) : Prop where
  hkey : s.key = key
  zero : s.initial_chunk_counter = 0#u64
  cs : CS s.chunk_state key s.chunk_state.chunk_counter flags []
  st : ∃ st, Mem s.cv_stack s.cv_stack_len st ∧ St key flags 0 s.chunk_state.chunk_counter.val l st

/-- The hasher after `l`: the last chunk is not in the stack. -/
def HS (CS : tree.ChunkState → Key → U64 → U32 → List U8 → Prop) (s : Hasher) (key : Key)
    (flags : U32) (l : List U8) : Prop :=
  ∃ a r st, l = a ++ r ∧ (r = [] → a = []) ∧ l.length ≤ Usize.max ∧ s.key = key ∧
    s.initial_chunk_counter = 0#u64 ∧ CS s.chunk_state key s.chunk_state.chunk_counter flags r ∧
    Mem s.cv_stack s.cv_stack_len st ∧ St key flags 0 s.chunk_state.chunk_counter.val a st

/-- Adding an aligned subtree of `2 ^ k` chunks: the merge loop, then the push. The new chunk state
`cs` is the caller's. -/
theorem add (hp : ParentSpec) (ht : TreeSpec) {F} (hF : IsMerge F) {key flags l st r cv}
    {s : Hasher} {n : U64} {c k : Nat} (hs : St key flags 0 (c * 2 ^ k) l st) (hk : s.key = key)
    (hf : s.chunk_state.flags = flags) (hm : Mem s.cv_stack s.cv_stack_len st)
    (hr : r.length = 2 ^ k * 1024) (hcv : cv = treeV key r (u64 (c * 2 ^ k)) flags 0#u32)
    (hn : n.val = c + 1) (hb : (l ++ r).length ≤ Usize.max) :
    ∃ m a m' cv' st', F s cv n = ok ({ s with cv_stack_len := m }, cv') ∧
      Hasher.push_stack { s with cv_stack_len := m } cv' =
        ok { s with cv_stack := a, cv_stack_len := m' } ∧
      Mem a m' st' ∧ St key flags 0 ((c + 1) * 2 ^ k) (l ++ r) st' := by
  have H : Pend key flags k c l st r cv := ⟨by simpa using hs.lift, hr, hcv⟩
  obtain ⟨m, cv', st', e, hm', H'⟩ := merge hp ht hF c H hk hf hm hn hb
  have hd := H'.depth 54 (by
    have h1 := H'.length
    have h2 : c + 1 ≤ (c + 1) * 2 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
    have h3 := max_le
    have h4 : U64.max < 2 ^ 54 * 1024 := by simp [U64.max, U64.numBits]
    rw [h1] at hb
    omega)
  obtain ⟨a, m', e', hm''⟩ := push (s := { s with cv_stack_len := m }) cv' hm' (by simpa using hd)
  exact ⟨m, a, m', cv', _, e, e', hm'', St.lower (h := 0) (by simpa using H')⟩

/-! ## The first and the last step -/

theorem new {CS} (hs : ChunkStateSpec CS) :
    ∃ s, Hasher.new = ok s ∧ HS CS s formal.environment.model.IV 0#u32 [] := by
  have e : compress.IV = formal.environment.model.IV := by
    simp only [compress.IV, formal.environment.model.IV]
  obtain ⟨st, h, hc⟩ := hs.new formal.environment.model.IV 0#u64 0#u32
  have hb := (hs.bound hc).2.1
  unfold Hasher.new Hasher.new_internal
  simp only [e, h, bind_tc_ok, bind_ok]
  refine ⟨_, rfl, [], [], [], rfl, fun _ => rfl, by simp, rfl, rfl, ?_, ⟨rfl, rfl⟩, ?_⟩
  · rw [hb]; exact hc
  · rw [hb]; exact .nil 0

theorem fold (hp : ParentSpec) (ht : TreeSpec) {key flags} {cs : tree.ChunkState}
    (hf : cs.flags = flags) {a : Array Cv 54#usize} {h c l st} (H : St key flags h c l st) :
    ∀ {n8 : U8} {n : Usize} {o : tree.Output} {ctr : U64} {r : List U8}, Mem a n8 st →
      n.val = st.length → OutputIs o ctr (treeV key r (u64 (c * 2 ^ h)) flags) →
      (st = [] → ctr = 0#u64) → (l ≠ [] → 0 < r.length) → r.length ≤ 2 ^ h * 1024 →
      (l ++ r).length ≤ Usize.max →
      ∃ o', Hasher.final_output_loop cs key a o n = ok o' ∧
        OutputIs o' 0#u64 (treeV key (l ++ r) 0#u64 flags) := by
  induction H with
  | nil h =>
    intro n8 n o ctr r hm hn ho hc _ _ _
    rw [Hasher.final_output_loop.eq_1, ite_eq_right (by scalar_tac)]
    refine ⟨o, rfl, ?_⟩
    rw [hc rfl] at ho
    simpa [u64_zero] using ho
  | @even h c l st _ ih =>
    intro n8 n o ctr r hm hn ho hc h0 hr hb
    have e : c * 2 ^ (h + 1) = 2 * c * 2 ^ h := by rw [Nat.pow_succ]; ring
    exact ih hm hn (by rw [e]; exact ho) hc h0
      (hr.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))) hb
  | @odd h c l st b H hb' ih =>
    intro n8 n o ctr r hm hn ho hc h0 hr hb
    have hpos : 0 < 2 ^ h := by positivity
    have h0 := h0 (by intro e; simp at e; simp [e.2] at hb')
    rw [Hasher.final_output_loop.eq_1, ite_eq_left (by simp at hn; scalar_tac)]
    obtain ⟨n', hn', en, -⟩ := exists_of_spec
      (Usize.sub_spec (x := n) (y := 1#usize) (by simp at *; omega))
    have en' : n'.val = st.length := by simp at *; omega
    obtain ⟨o', ho', io⟩ := hp.output key (tv key flags b (2 * c * 2 ^ h))
      (treeV key r (u64 ((2 * c + 1) * 2 ^ h)) flags 0#u32) flags
    simp only [hn', bind_tc_ok, bind_ok, hm.get _ en', ho.cv, hf, ho']
    have hl := H.length
    have e : c * 2 ^ (h + 1) = 2 * c * 2 ^ h := by rw [Nat.pow_succ]; ring
    rw [List.append_assoc]
    have ⟨n8', hn8⟩ : ∃ n8' : U8, n8'.val = st.length := by
      obtain ⟨x, _, e⟩ := exists_of_spec
        (U8.sub_spec (x := n8) (y := 1#u8) (by have := hm.1; simp at *; omega))
      exact ⟨x, by have := hm.1; simp at *; omega⟩
    refine ih (hm.tail hn8) en' ?_ (fun _ => rfl) (by simp; omega)
      (by rw [List.length_append, Nat.pow_succ]; omega) (by rw [← List.append_assoc]; exact hb)
    convert io using 1
    funext root
    rw [e, node ht (h := h) root hb' h0 hr]
    · congr 2; ring
    · rw [← e]; simp only [List.length_append] at hb ⊢; omega

theorem finalize (hp : ParentSpec) (ht : TreeSpec) {CS} (hs : ChunkStateSpec CS)
    {s key flags l} (H : HS CS s key flags l) :
    Hasher.finalize s = ok (treeV key l 0#u64 flags 8#u32) := by
  obtain ⟨a, r, st, rfl, h0, hb, rfl, hz, hc, hm, H⟩ := H
  obtain ⟨hr, -, hf⟩ := hs.bound hc
  obtain ⟨o, ho, io⟩ := hs.output hc
  have := core.convert.num.FromUsizeU8.from_val_eq s.cv_stack_len
  obtain ⟨o', ho', io'⟩ := fold hp ht hf H (o := o) (ctr := s.chunk_state.chunk_counter) (r := r)
    (n := core.convert.num.FromUsizeU8.from s.cv_stack_len) hm (by rw [this, hm.1])
    (by convert io using 1; funext root; simp [ht.leaf _ _ _ _ _ hr])
    (by
      rintro rfl
      have : ∀ {h c l st}, St s.key flags h c l st → st = [] → c = 0 := by
        intro h c l st H
        induction H with
        | nil => simp
        | even _ ih => intro e; simp [ih e]
        | odd => simp
      exact UScalar.eq_of_val_eq (by simpa using this H rfl))
    (by intro h; by_contra h'; exact h (h0 (List.eq_nil_of_length_eq_zero (by omega))))
    (by simpa using hr) hb
  unfold Hasher.finalize Hasher.final_output
  simp only [hz, ite_true, ho, lift, bind_tc_ok, bind_ok, ho', io'.root rfl]

/-- The start of a chunk after the subtrees over `l`, and the last chunk `r`. -/
theorem Mid.last {CS} (hs : ChunkStateSpec CS) {s key flags l} (H : Mid CS s key flags l)
    (r : Slice U8) (h0 : r.val ≠ []) (hr : r.val.length ≤ 1024)
    (hb : (l ++ r.val).length ≤ Usize.max) :
    ∃ cs, tree.ChunkState.update s.chunk_state r = ok cs ∧
      HS CS { s with chunk_state := cs } key flags (l ++ r.val) := by
  obtain ⟨cs, e, hc⟩ := hs.update r H.cs (by simpa using hr)
  obtain ⟨st, hm, hst⟩ := H.st
  have hb' := (hs.bound hc).2.1
  exact ⟨cs, e, l, r.val, st, rfl, fun e => absurd e h0, hb, H.hkey, H.zero,
    by simpa only [hb', List.nil_append] using hc, hm, by simpa only [hb'] using hst⟩

/-- A power of two of chunks that fits in a slice leaves room for one more chunk. -/
theorem room {k : Nat} (h : 2 ^ k * 1024 ≤ Usize.max) : 2 ^ k * 1024 + 1024 ≤ Usize.max := by
  obtain ⟨w, hw, hm⟩ : ∃ w, 11 ≤ w ∧ Usize.max + 1 = 2 ^ w * 2 := by
    simp only [Usize.max, Usize.numBits, UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h]
    · exact ⟨31, by omega, rfl⟩
    · exact ⟨63, by omega, rfl⟩
  have h11 : 2 ^ 11 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have e : 2 ^ (k + 10) = 2 ^ k * 1024 := by rw [Nat.pow_add]
  have : k + 10 < w + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1
    (by rw [e, Nat.pow_succ]; omega)
  have h2 : 2 ^ (k + 10) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  rw [e] at h2
  norm_num at h11
  linarith

/-- The merge loop and the push over the subtree `r` of `2 ^ k` chunks, once the chunk counter has
moved past it. -/
theorem Mid.add (hp : ParentSpec) (ht : TreeSpec) (ho : OneShot) {CS} (hs : ChunkStateSpec CS)
    {F} (hF : IsMerge F) {s : Hasher} {key flags l} (H : Mid CS s key flags l) (r : Slice U8)
    {k : Nat} (hd : 2 ^ k ∣ s.chunk_state.chunk_counter.val) (hr : r.val.length = 2 ^ k * 1024)
    (hb : (l ++ r.val).length ≤ Usize.max) {ctr n : U64}
    (hc : ctr.val = s.chunk_state.chunk_counter.val + 2 ^ k) (hn : n.val = ctr.val / 2 ^ k) :
    ∃ cv m cv' a m',
      tree.compress_subtree_non_root s.key r s.chunk_state.chunk_counter s.chunk_state.flags =
        ok cv ∧
      F { s with chunk_state := { s.chunk_state with chunk_counter := ctr } } cv n =
        ok ({ s with chunk_state := { s.chunk_state with chunk_counter := ctr },
                     cv_stack_len := m }, cv') ∧
      Hasher.push_stack { s with chunk_state := { s.chunk_state with chunk_counter := ctr },
                                 cv_stack_len := m } cv' =
        ok { s with chunk_state := { s.chunk_state with chunk_counter := ctr },
                    cv_stack := a, cv_stack_len := m' } ∧
      Mid CS { s with chunk_state := { s.chunk_state with chunk_counter := ctr },
                      cv_stack := a, cv_stack_len := m' } key flags (l ++ r.val) := by
  obtain ⟨st, hm, hst⟩ := H.st
  obtain ⟨c, hcc⟩ := hd
  rw [Nat.mul_comm] at hcc
  have hf := (hs.bound H.cs).2.2
  have hl := hst.length
  have hpk : 0 < 2 ^ k := by positivity
  have hmax := max_le
  have hla : (l ++ r.val).length = l.length + r.val.length := List.length_append
  have hu : u64 (c * 2 ^ k) = s.chunk_state.chunk_counter := by rw [← hcc, u64_val']
  have hc' : ctr.val = (c + 1) * 2 ^ k := by rw [hc, hcc]; ring
  obtain ⟨m, a, m', cv', st', e1, e2, hm', hst'⟩ := StreamCore.add hp ht hF
    (s := { s with chunk_state := { s.chunk_state with chunk_counter := ctr } })
    (cv := treeV key r.val (u64 (c * 2 ^ k)) flags 0#u32) (n := n)
    (hcc ▸ hst) H.hkey hf hm hr rfl (by rw [hn, hc', Nat.mul_div_cancel _ hpk]) hb
  refine ⟨_, m, cv', a, m', ?_, e1, e2, H.hkey, H.zero, hs.move ctr H.cs, st', hm', ?_⟩
  · unfold tree.compress_subtree_non_root
    rw [ho _ _ _ _ _ (hr ▸ room (k := k) (by omega)) (by simp at hl; omega), H.hkey, hf, hu]; rfl
  · show St key flags 0 ctr.val _ _
    rw [hc']; exact hst'

/-- A full chunk that is not the last: its value, the merge loop, the push, and a new chunk. -/
theorem chunk (hp : ParentSpec) (ht : TreeSpec) {CS} (hs : ChunkStateSpec CS) {F}
    (hF : IsMerge F) {s : Hasher} {flags a st} {r : List U8}
    (hr : r.length = 1024) (hb : (a ++ r).length ≤ Usize.max)
    (hz : s.initial_chunk_counter = 0#u64)
    (hc : CS s.chunk_state s.key s.chunk_state.chunk_counter flags r)
    (hm : Mem s.cv_stack s.cv_stack_len st)
    (hst : St s.key flags 0 s.chunk_state.chunk_counter.val a st) :
    ∃ o cv nc m cv' b m' cs, tree.ChunkState.output s.chunk_state = ok o ∧
      tree.Output.chaining_value o = ok cv ∧
      s.chunk_state.chunk_counter + 1#u64 = ok nc ∧ nc - s.initial_chunk_counter = ok nc ∧
      F s cv nc = ok ({ s with cv_stack_len := m }, cv') ∧
      Hasher.push_stack { s with cv_stack_len := m } cv' =
        ok { s with cv_stack := b, cv_stack_len := m' } ∧
      tree.ChunkState.new s.key nc s.chunk_state.flags = ok cs ∧
      Mid CS { s with chunk_state := cs, cv_stack := b, cv_stack_len := m' } s.key flags
        (a ++ r) := by
  have hf := (hs.bound hc).2.2
  have hl := hst.length
  have hmax := max_le
  have hla : (a ++ r).length = a.length + r.length := List.length_append
  obtain ⟨o, ho, io⟩ := hs.output hc
  obtain ⟨nc, hnc, enc⟩ := exists_of_spec
    (U64.add_spec (x := s.chunk_state.chunk_counter) (y := 1#u64) (by simp at *; omega))
  have enc' : nc.val = s.chunk_state.chunk_counter.val + 1 := by simpa using enc
  obtain ⟨nc', hnc', enc2⟩ := exists_of_spec
    (U64.sub_spec (x := nc) (y := s.initial_chunk_counter) (by rw [hz]; simp))
  obtain rfl : nc' = nc := UScalar.eq_of_val_eq (by rw [hz] at enc2; simp at enc2; omega)
  obtain ⟨m, b, m', cv', st', e1, e2, hm', hst'⟩ := StreamCore.add hp ht hF (s := s) (n := nc')
    (k := 0) (r := r) (c := s.chunk_state.chunk_counter.val) (by simpa using hst) rfl hf hm
    (by simpa using hr) rfl enc' hb
  obtain ⟨cs, e3, hcs⟩ := hs.new s.key nc' flags
  have hb' := (hs.bound hcs).2.1
  refine ⟨o, _, nc', m, cv', b, m', cs, ho, ?_, hnc, hnc', e1, e2, hf ▸ e3, rfl, hz, ?_, st',
    hm', ?_⟩
  · rw [io.cv, ← ht.leaf _ _ _ _ _ hr.le]; simp
  · show CS cs _ cs.chunk_counter _ _
    rw [hb']; exact hcs
  · show St _ _ 0 cs.chunk_counter.val _ _
    rw [hb', enc']; simpa using hst'

/-! ## Powers of two -/

theorem tz_dvd (w x : Nat) : 2 ^ Nat.trailingZeros w x ∣ x := by
  induction w generalizing x with
  | zero => simp [Nat.trailingZeros]
  | succ w ih =>
    unfold Nat.trailingZeros
    split
    · obtain ⟨c, hc⟩ := ih (x / 2)
      exact ⟨c, by rw [Nat.pow_succ, Nat.mul_right_comm, ← hc]; omega⟩
    · simp

theorem tz_le (w x : Nat) : Nat.trailingZeros w x ≤ w := by
  induction w generalizing x with
  | zero => simp [Nat.trailingZeros]
  | succ w ih =>
    unfold Nat.trailingZeros
    split
    · have := ih (x / 2); omega
    · omega

theorem tz_pow {w k : Nat} (h : k < w) : Nat.trailingZeros w (2 ^ k) = k := by
  induction w generalizing k with
  | zero => omega
  | succ w ih =>
    unfold Nat.trailingZeros
    cases k with
    | zero => simp
    | succ k => rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega), ih (by omega)]; simp

/-- A number of at most 64 as the model of `trailing_zeros` and `ilog2` returns it. -/
theorem u32_mk (n : Nat) (h : n ≤ 64) : (⟨n⟩ : U32).val = n := by
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

theorem bind_eq {α β : Type} {x : Result α} {f : α → Result β} {v : α} {y : Result β}
    (h : x = ok v) (h' : f v = y) : (x >>= f) = y := by
  rw [h, ← h']; simp

theorem assoc {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ) :
    ((x >>= f) >>= g) = x >>= fun a => f a >>= g := Std.bind_assoc x f g

theorem ok_of_bind {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (x >>= f) = ok y) : ∃ v, x = ok v ∧ f v = ok y := by
  cases x with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | _ => simp at h

theorem tz_u64 (x : U64) :
    (core.num.U64.trailing_zeros x).val = Nat.trailingZeros 64 x.val := by
  unfold core.num.U64.trailing_zeros
  have h : U64.numBits = 64 := by simp only [U64.numBits, UScalarTy.numBits]
  rw [u32_mk _ ((tz_le _ _).trans h.le), h]

theorem min_usize (a b : Usize) : (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  unfold core.cmp.impls.OrdUsize.min
  split <;> scalar_tac

theorem min_u32 (a b : U32) : (core.cmp.impls.OrdU32.min a b).val = min a.val b.val := by
  unfold core.cmp.impls.OrdU32.min
  split <;> scalar_tac

/-- The number of whole chunks that leave at least one byte. -/
theorem full (n : Usize) (h : 1024 < n.val) :
    ∃ i rf, n - 1#usize = ok i ∧ i / CHUNK_LEN = ok rf ∧ rf.val = (n.val - 1) / 1024 := by
  obtain ⟨i, h1, e1⟩ := exists_of_spec
    (Usize.sub_spec (x := n) (y := 1#usize) (by simp; omega))
  replace e1 : i.val = n.val - 1 := by simp at e1; omega
  obtain ⟨rf, h2, e2⟩ := exists_of_spec
    (Usize.div_spec i (y := CHUNK_LEN) (by simp [global_simps]))
  exact ⟨i, rf, h1, h2, by rw [e2, e1]; simp [global_simps]⟩

theorem ilog2 {p : Usize} (h : p.val ≠ 0) :
    ∃ lg, core.num.Usize.ilog2 p = ok lg ∧ lg.val = p.val.log2 := by
  have : p.val.log2 < 64 := (Nat.log2_lt h).2 (by
    have := p.hBounds
    have := max_le
    have : U64.max < 2 ^ 64 := by simp [U64.max, U64.numBits]
    scalar_tac)
  exact ⟨_, by unfold core.num.Usize.ilog2; rw [ite_eq_right h], u32_mk _ (by omega)⟩

theorem shl {x : U32} (h : 2 ^ x.val ≤ Usize.max) :
    ∃ y : Usize, 1#usize <<< x = ok y ∧ y.val = 2 ^ x.val := by
  have hm : Usize.max < 2 ^ System.Platform.numBits := by
    simp only [Usize.max, Usize.numBits, UScalarTy.numBits]
    have : 0 < 2 ^ System.Platform.numBits := by positivity
    omega
  obtain ⟨y, hy, e, -⟩ := exists_of_spec (Usize.ShiftLeft_spec 1#usize x
    ((Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (by omega)))
  refine ⟨y, hy, ?_⟩
  rw [e, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  · simp
  · simp only [Usize.size, Usize.numBits, UScalarTy.numBits]; simp; omega

/-- What a loop of `update` over whole subtrees does. -/
def IsLoop (CS : tree.ChunkState → Key → U64 → U32 → List U8 → Prop)
    (G : Hasher → Slice U8 → Result (Hasher × Slice U8)) : Prop :=
  ∀ {s key flags l} (i : Slice U8), Mid CS s key flags l → i.val ≠ [] →
    (l ++ i.val).length ≤ Usize.max →
    ∃ s' i' l', G s i = ok (s', i') ∧ Mid CS s' key flags l' ∧ i'.val ≠ [] ∧
      i'.val.length ≤ 1024 ∧ l' ++ i'.val = l ++ i.val

theorem upto (x : Usize) (s : Slice U8) (h : x.val ≤ s.val.length) :
    ∃ s' : Slice U8, core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := x } = ok s' ∧
      s'.val = s.val.take x.val := by
  obtain ⟨s', h', e, -⟩ := exists_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := x } s h)
  exact ⟨s', h', by rw [e]; simp [List.slice]⟩

theorem onward (x : Usize) (s : Slice U8) (h : x.val ≤ s.val.length) :
    ∃ s' : Slice U8, core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s { start := x } = ok s' ∧
      s'.val = s.val.drop x.val := by
  obtain ⟨s', h', e, -⟩ := exists_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := x } s h)
  exact ⟨s', h', e⟩

theorem is_empty (s : Slice U8) : core.slice.Slice.is_empty s = ok (decide (s.val = [])) := by
  simp [core.slice.Slice.is_empty, Slice.length]

/-- What one turn of a loop of `update` computes before it merges, for the subtree of `2 ^ k`
chunks that it chose. -/
theorem turn (hp : ParentSpec) (ht : TreeSpec) (ho : OneShot) {CS} (hs : ChunkStateSpec CS)
    {F} (hF : IsMerge F) {s : Hasher} {key flags l} (H : Mid CS s key flags l) (i : Slice U8)
    (hb : (l ++ i.val).length ≤ Usize.max) {k : Nat} {al : Usize} {sh : U32}
    (hal : al.val = 2 ^ k) (hd : 2 ^ k ∣ s.chunk_state.chunk_counter.val)
    (hlt : 2 ^ k * 1024 < i.val.length) (hsh : sh.val = k) :
    ∃ sb r i' cv ctr n m cv' a m', al * CHUNK_LEN = ok sb ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) i
        { «end» := sb } = ok r ∧
      tree.compress_subtree_non_root s.key r s.chunk_state.chunk_counter s.chunk_state.flags =
        ok cv ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) i
        { start := sb } = ok i' ∧
      s.chunk_state.chunk_counter + UScalar.cast .U64 al = ok ctr ∧
      ctr - s.initial_chunk_counter = ok ctr ∧ ctr >>> sh = ok n ∧
      F { s with chunk_state := { s.chunk_state with chunk_counter := ctr } } cv n =
        ok ({ s with chunk_state := { s.chunk_state with chunk_counter := ctr },
                     cv_stack_len := m }, cv') ∧
      Hasher.push_stack { s with chunk_state := { s.chunk_state with chunk_counter := ctr },
                                 cv_stack_len := m } cv' =
        ok { s with chunk_state := { s.chunk_state with chunk_counter := ctr },
                    cv_stack := a, cv_stack_len := m' } ∧
      Mid CS { s with chunk_state := { s.chunk_state with chunk_counter := ctr },
                      cv_stack := a, cv_stack_len := m' } key flags (l ++ r.val) ∧
      i'.val ≠ [] ∧ i'.val.length < i.val.length ∧ r.val ++ i'.val = i.val := by
  have hmax := max_le
  have hm4 : U64.max < 2 ^ 64 := by simp [U64.max, U64.numBits]
  have hpk : 0 < 2 ^ k := by positivity
  have hk : k < 64 := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1
    (by have := i.property; omega)
  have hla : (l ++ i.val).length = l.length + i.val.length := List.length_append
  obtain ⟨st, hm, hst⟩ := H.st
  have hl := hst.length
  obtain ⟨sb, h1, e1⟩ := exists_of_spec
    (Usize.mul_spec (x := al) (y := CHUNK_LEN) (by simp [global_simps, hal]; omega))
  replace e1 : sb.val = 2 ^ k * 1024 := by rw [e1, hal]; simp [global_simps]
  obtain ⟨r, h2, e2⟩ := upto sb i (by omega)
  obtain ⟨i', h3, e3⟩ := onward sb i (by omega)
  have hcast : (UScalar.cast .U64 al : U64).val = 2 ^ k := by
    rw [UScalar.cast_val_eq, hal]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  obtain ⟨ctr, h4, e4⟩ := exists_of_spec
    (U64.add_spec (x := s.chunk_state.chunk_counter) (y := UScalar.cast .U64 al)
      (by rw [hcast]; simp at hl; omega))
  rw [hcast] at e4
  obtain ⟨ctr', h5, e5⟩ := exists_of_spec
    (U64.sub_spec (x := ctr) (y := s.initial_chunk_counter) (by rw [H.zero]; simp))
  obtain rfl : ctr' = ctr := UScalar.eq_of_val_eq (by rw [H.zero] at e5; simp at e5; omega)
  obtain ⟨n, h6, e6, -⟩ := exists_of_spec (U64.ShiftRight_spec ctr' sh (by omega))
  rw [hsh, Nat.shiftRight_eq_div_pow] at e6
  have hrl : r.val.length = 2 ^ k * 1024 := by rw [e2, List.length_take]; omega
  have hri : r.val ++ i'.val = i.val := by rw [e2, e3, List.take_append_drop]
  have hil : i'.val.length = i.val.length - 2 ^ k * 1024 := by rw [e3, List.length_drop, e1]
  obtain ⟨cv, m, cv', a, m', c1, c2, c3, c4⟩ := H.add hp ht ho hs hF r hd hrl
    (by rw [List.length_append]; omega) e4 e6
  exact ⟨sb, r, i', cv, ctr', n, m, cv', a, m', h1, h2, c1, h3, h4, h5, h6, c2, c3, c4,
    by intro e; rw [e] at hil; simp at hil; omega, by omega, hri⟩

end Blake3.StreamCore
