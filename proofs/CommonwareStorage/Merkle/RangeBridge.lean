module

public import CommonwareStorage.Merkle.RangeClaim
public import CommonwareStorage.Merkle.Assumed

/-! # Production's range verifier computes the root of `range_root`

`Proof::reconstruct_root_inner` (`storage/src/merkle/proof.rs`), without collection, on a nonempty
iterator of elements, returns a root exactly when `range::range_root` over the `FamilyNodes` of the
same hasher returns it, so `Proof::verify_range_inclusion` accepts exactly the roots that match
one of `range_root`. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal.range_bridge
open commonware_storage.merkle.proof commonware_storage.merkle.formal.environment.proof
open commonware_storage.merkle.formal

local notation "NI" => merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes
local notation "NX" FI:max =>
  core.iter.traits.iterator.Iterator.next
    (merkle.Family.coreitertraitsiteratorIteratorSelf_peaks_tyPairPositionU32Inst FI)

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.location.Location merkle.position.Position

/-! ## Which peaks lie before, over and after the range -/

section Model

variable {N D : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

/-- The peak's leaves all lie before location `s`. -/
def IsBefore (s : Nat) (pk : element.Peak) : Bool :=
  decide (pk.start.val + 2 ^ pk.height.val ≤ s)

/-- The peak overlaps the locations `[s, e)`. -/
def IsOver (s e : Nat) (pk : element.Peak) : Bool :=
  !IsBefore s pk && decide (pk.start.val < e)

/-- The peak's leaves all lie at or after location `e`, and not before `s`. -/
def IsAfter (s e : Nat) (pk : element.Peak) : Bool :=
  !IsBefore s pk && decide (e ≤ pk.start.val)

theorem rh_filter {α : Type _} (p : α → Bool) :
    ∀ (l : List α) (a b : Nat), a ≤ b → b ≤ l.length →
    (∀ j (h : j < l.length), (p l[j] = true ↔ a ≤ j ∧ j < b)) →
    l.filter p = (l.drop a).take (b - a)
  | [], a, b, _, _, _ => by simp
  | x :: xs, a, b, hab, hb, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have hs : ∀ j (hj : j < xs.length), (p xs[j] = true ↔ a - 1 ≤ j ∧ j < b - 1) := by
      intro j hj
      have := h (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this]
      constructor <;> intro h' <;> omega
    have ih := rh_filter p xs (a - 1) (b - 1) (by omega) (by simp at hb; omega) hs
    rw [List.filter_cons]
    by_cases ha : a = 0
    · subst ha
      by_cases hb0 : b = 0
      · have : p x = false := by
          cases hpx : p x
          · rfl
          · exact absurd (h0.mp hpx).2 (by omega)
        subst hb0
        simp [this, ih]
      · have : p x = true := h0.mpr ⟨le_refl _, by omega⟩
        simp only [this, ite_true, ih]
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        simp
    · have : p x = false := by
        cases hpx : p x
        · rfl
        · exact absurd (h0.mp hpx).1 (by omega)
      simp only [this, ih, Bool.false_eq_true, ite_false]
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [List.drop_succ_cons, show b - (a' + 1) = b - 1 - (a' + 1 - 1) by omega]
      simp only [Nat.add_sub_cancel]

/-- Over valid peaks, the peak at `first`, the first that does not end before `s < n`, exists and
starts at or before `s`. -/
theorem rh_first_holds (peaks : List element.Peak) (n s : Nat) (v : ValidFrom peaks 0 n)
    (hsn : s < n) (first : Nat)
    (h4 : ∀ j (h : j < peaks.length), j < first → EndsBefore peaks[j] s)
    (h5 : ∀ h : first < peaks.length, ¬EndsBefore peaks[first] s) :
    ∃ h : first < peaks.length, peaks[first].start.val ≤ s := by
  obtain ⟨j, hj, hh⟩ := validFrom_cover peaks 0 n v s (by omega) hsn
  simp only [HoldsLoc] at hh
  have hjf : first ≤ j := by
    by_contra hc
    have := h4 j hj (by omega)
    simp only [EndsBefore] at this
    omega
  have hf : first < peaks.length := by omega
  refine ⟨hf, ?_⟩
  by_cases he : j = first
  · subst he; exact hh.2.1
  · have hm := validFrom_mono peaks 0 n v first j hf hj (by omega)
    have := hh.2.1
    have := Nat.two_pow_pos peaks[first].height.val
    omega

theorem rh_classify (peaks : List element.Peak) (n s e : Nat) (v : ValidFrom peaks 0 n)
    (first last : Nat) (hfl : first ≤ last) (hl : last ≤ peaks.length)
    (h4 : ∀ j (h : j < peaks.length), j < first → EndsBefore peaks[j] s)
    (h5 : ∀ h : first < peaks.length, ¬EndsBefore peaks[first] s)
    (h6 : ∀ j (h : j < peaks.length), first ≤ j → j < last → peaks[j].start.val < e)
    (h7 : ∀ h : last < peaks.length, e ≤ peaks[last].start.val) :
    peaks.filter (IsBefore s) = peaks.take first ∧
    peaks.filter (IsOver s e) = (peaks.drop first).take (last - first) ∧
    peaks.filter (IsAfter s e) = peaks.drop last := by
  have hb : ∀ j (h : j < peaks.length), (IsBefore s peaks[j] = true ↔ j < first) := by
    intro j h
    have := Nat.two_pow_pos peaks[j].height.val
    simp only [IsBefore, decide_eq_true_eq]
    constructor
    · intro hj
      by_contra hc
      have hf : first < peaks.length := by omega
      have h5' := h5 hf
      have g := validFrom_get peaks 0 n v first hf
      have := Nat.two_pow_pos peaks[first].height.val
      simp only [EndsBefore] at h5'
      by_cases hjf : j = first
      · subst hjf; exact h5' ⟨g.2.1, by omega, by omega⟩
      · have := validFrom_mono peaks 0 n v first j hf h (by omega)
        exact h5' ⟨g.2.1, by omega, by omega⟩
    · intro hj
      have := h4 j h hj
      simp only [EndsBefore] at this
      omega
  have ha : ∀ j (h : j < peaks.length), last ≤ j → e ≤ peaks[j].start.val := by
    intro j h hj
    have hl' : last < peaks.length := by omega
    have := h7 hl'
    by_cases hjl : j = last
    · subst hjl; exact this
    · have := validFrom_mono peaks 0 n v last j hl' h (by omega)
      have := Nat.two_pow_pos peaks[last].height.val
      omega
  refine ⟨?_, ?_, ?_⟩
  · have := rh_filter (IsBefore s) peaks 0 first (by omega) (by omega)
      (fun j h => by rw [hb j h]; omega)
    simpa using this
  · refine rh_filter _ peaks first last hfl hl (fun j h => ?_)
    have hbj := hb j h
    simp only [IsOver, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · by_contra hc
        have := hbj.mpr (by omega)
        rw [h1] at this
        cases this
      · by_contra hc
        have := ha j h (by omega)
        omega
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h6 j h h1 h2⟩
      cases hx : IsBefore s peaks[j]
      · rfl
      · exact absurd (hbj.mp hx) (by omega)
  · have := rh_filter (IsAfter s e) peaks last peaks.length hl (le_refl _) (fun j h => by
      have hbj := hb j h
      simp only [IsAfter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h⟩
        by_contra hc
        by_cases hjf : j < first
        · have := hbj.mpr hjf
          rw [h1] at this
          cases this
        · have := h6 j h (by omega) (by omega)
          omega
      · rintro ⟨h1, -⟩
        refine ⟨?_, ha j h h1⟩
        cases hx : IsBefore s peaks[j]
        · rfl
        · exact absurd (hbj.mp hx) (by omega))
    rw [this, List.take_of_length_le (by simp)]

/-! ## The siblings a subtree reads -/

variable (law : Lawful H A nodes)

/-- The subtrees, within the subtree at `p` with `2 ^ n` leaves from location `f`, that a range
proof of the locations `[s, e)` holds one sibling digest for, in left-first depth-first order:
each as its position, height and first location. -/
noncomputable def sibsN (s e : Nat) : Std.U64 → Nat → Nat → List (Std.U64 × Nat × Nat)
  | p, 0, f => if e ≤ f ∨ f + 1 ≤ s then [(p, 0, f)] else []
  | p, n + 1, f =>
    if e ≤ f ∨ f + 2 ^ (n + 1) ≤ s then [(p, n + 1, f)]
    else if s ≤ f ∧ f + 2 ^ (n + 1) ≤ e then []
    else sibsN s e (childrenN law p (n + 1)).1 n f ++
      sibsN s e (childrenN law p (n + 1)).2 n (f + 2 ^ n)

theorem rh_sibsN_inside (s e : Nat) (p : Std.U64) (n f : Nat) (h1 : s ≤ f)
    (h2 : f + 2 ^ n ≤ e) :
    sibsN law s e p n f = [] := by
  have := Nat.two_pow_pos n
  cases n with
  | zero => simp only [sibsN]; rw [ite_eq_right (by simp only [Nat.pow_zero] at h2; omega)]
  | succ n => rw [sibsN, ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]

theorem rh_sibsN_split (s e : Nat) (p : Std.U64) (n f : Nat)
    (h : ¬(e ≤ f ∨ f + 2 ^ (n + 1) ≤ s)) :
    (sibsN law s e p (n + 1) f).length =
      (sibsN law s e (childrenN law p (n + 1)).1 n f).length +
        (sibsN law s e (childrenN law p (n + 1)).2 n (f + 2 ^ n)).length := by
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  rw [sibsN, ite_eq_right h]
  split_ifs with hin
  · rw [rh_sibsN_inside law s e _ n f (by omega) (by omega),
      rh_sibsN_inside law s e _ n (f + 2 ^ n) (by omega) (by omega)]
    rfl
  · simp

/-- `sibling_count` counts the honest siblings of a subtree. -/
theorem rh_sibling_count (s e : Std.U64) (n : Nat) : ∀ (height : Std.U32) (first p : Std.U64),
    height.val = n → n < 64 → first.val + 2 ^ n ≤ U64.max →
    (sibsN law s.val e.val p n first.val).length ≤ Usize.max →
    range.sibling_count height first s e ⦃ r =>
      r.val = (sibsN law s.val e.val p n first.val).length ⦄ := by
  induction n with
  | zero =>
    intro height first p hn hb hf hl
    unfold range.sibling_count
    simp only [sibsN]
    step*
  | succ n ih =>
    intro height first p hn hb hf hl
    unfold range.sibling_count
    have hpos := Nat.two_pow_pos n
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have hsplit := rh_sibsN_split law s.val e.val p n first.val
    have hrec : ∀ (i2 : Std.U32) (f2 : Std.U64), i2.val = n →
        (f2.val = first.val ∨ f2.val = first.val + 2 ^ n) →
        ¬(e.val ≤ first.val ∨ first.val + 2 ^ (n + 1) ≤ s.val) →
        range.sibling_count i2 f2 s e ⦃ r =>
          r.val = (sibsN law s.val e.val (if f2.val = first.val then (childrenN law p (n + 1)).1
            else (childrenN law p (n + 1)).2) n f2.val).length ⦄ := by
      intro i2 f2 h1 hf2 h3
      have hl' := hsplit h3
      rcases hf2 with hf2 | hf2
      · rw [ite_eq_left hf2]
        exact ih i2 f2 _ h1 (by omega) (by omega) (by rw [hf2]; omega)
      · rw [ite_eq_right (by omega)]
        exact ih i2 f2 _ h1 (by omega) (by omega) (by rw [hf2]; omega)
    have hi2 : ∀ i2 : Std.U32, i2.val = height.val - 1 → i2.val = n := fun i2 h => by omega
    step*
    all_goals clear hrec ih hi2
    all_goals try rw [hn] at i1_post
    all_goals try (have hi2' : i2.val = n := by omega
                   rw [hi2'] at half_post)
    · rw [sibsN, ite_eq_left (Or.inl (show e.val ≤ first.val from ‹first ≥ e›))]; simp
    · have hi : i1.val ≤ i.val := ‹i ≥ i1›
      rw [sibsN, ite_eq_left (Or.inr (by omega))]; simp
    · rw [u64_max_val]; omega
    · exfalso
      have : i3.val < half.val := ‹half > i3›
      rw [u64_rmax] at i3_post
      omega
    all_goals try
      (have hne : ¬e.val ≤ first.val := fun h => ‹¬first ≥ e› h
       have hi4 : i4.val = first.val + 2 ^ n := by rw [i4_post, half_post]
       have hne2 : ¬first.val + 2 ^ n = first.val := by omega
       simp only [hi4, ite_true, hne2, ite_false] at left_post right_post)
    · have hi : i.val < i1.val := Nat.lt_of_not_le ‹¬i ≥ i1›
      have hs := hsplit (by omega)
      have : i5.val < left.val := ‹left > i5›
      exfalso
      omega
    · have hi : i.val < i1.val := Nat.lt_of_not_le ‹¬i ≥ i1›
      have hs := hsplit (by omega)
      rw [r_post, left_post, right_post, hs]
    · rw [u64_max_val]; omega
    · exfalso
      have : i3.val < half.val := ‹half > i3›
      rw [u64_rmax] at i3_post
      omega
    · have hi : s.val ≤ first.val := Nat.le_of_not_lt ‹¬first < s›
      have hs := hsplit (by omega)
      have : i5.val < left.val := ‹left > i5›
      exfalso
      omega
    · have hi : s.val ≤ first.val := Nat.le_of_not_lt ‹¬first < s›
      have hs := hsplit (by omega)
      rw [r_post, left_post, right_post, hs]

/-- `total_siblings` counts the honest siblings of the peaks `[k, last)`. -/
theorem rh_total (peaks : Slice element.Peak) (last : Std.Usize) (s e : Std.U64)
    (hl : last.val ≤ peaks.length)
    (hpk : ∀ j (h : j < peaks.val.length), peaks.val[j].height.val < 64 ∧
      peaks.val[j].start.val + 2 ^ peaks.val[j].height.val ≤ U64.max) (m : Nat) :
    ∀ (k : Std.Usize), last.val - k.val = m → k.val ≤ last.val →
      (((peaks.val.drop k.val).take (last.val - k.val)).flatMap (fun pk =>
        sibsN law s.val e.val pk.position pk.height.val pk.start.val)).length ≤ Usize.max →
      range.total_siblings peaks k last s e ⦃ r => ∃ v : Std.Usize, r = some v ∧
        v.val = (((peaks.val.drop k.val).take (last.val - k.val)).flatMap (fun pk =>
          sibsN law s.val e.val pk.position pk.height.val pk.start.val)).length ⦄ := by
  induction m with
  | zero =>
    intro k hm hk hlen
    unfold range.total_siblings
    step*
    all_goals exact ⟨_, rfl, by simp [show last.val - k.val = 0 by omega]⟩
  | succ m ih =>
    intro k hm hk hlen
    have hk' : k.val < peaks.val.length := by simp only [Slice.length] at hl; omega
    have hsc : ∀ q : element.Peak, q.height.val < 64 →
        q.start.val + 2 ^ q.height.val ≤ U64.max →
        (sibsN law s.val e.val q.position q.height.val q.start.val).length ≤ Usize.max →
        range.sibling_count q.height q.start s e ⦃ r =>
          r.val = (sibsN law s.val e.val q.position q.height.val q.start.val).length ⦄ :=
      fun q h1 h2 h3 =>
        rh_sibling_count law s e q.height.val q.height q.start q.position rfl h1 h2 h3
    have hdec : (peaks.val.drop k.val).take (last.val - k.val) = peaks.val[k.val] ::
        (peaks.val.drop (k.val + 1)).take (last.val - (k.val + 1)) := by
      rw [List.drop_eq_getElem_cons hk',
        show last.val - k.val = (last.val - (k.val + 1)) + 1 by omega,
        List.take_succ_cons]
    have hlen2 := hlen
    rw [hdec, List.flatMap_cons, List.length_append] at hlen2
    have hpk' := hpk k.val hk'
    unfold range.total_siblings
    step*
    all_goals try subst p_post
    all_goals try (have hi1 : i1.val = k.val + 1 := i1_post)
    all_goals try rw [hi1] at o_post1
    have hv : val = v := by
      rw [o_post, ‹cf = core.ops.control_flow.ControlFlow.Continue val›] at cf_post
      simpa using cf_post
    subst hv
    refine ⟨_, rfl, ?_⟩
    rw [hdec, List.flatMap_cons, List.length_append, i3_post, count_post, o_post1]

theorem rh_spec_and {α : Type _} {m : Result α} {P Q : α → Prop} (h1 : m ⦃ x => P x ⦄)
    (h2 : m ⦃ x => Q x ⦄) : m ⦃ x => P x ∧ Q x ⦄ := by
  cases m <;> simp_all

/-- Over valid peaks, `range_layout` finds a peak overlapping a nonempty range inside the
structure. -/
theorem rh_layout_some (peaks : Slice element.Peak) (inactive : Std.Usize) (backward : Bool)
    (s e : Std.U64) (n : Nat) (v : ValidFrom peaks.val 0 n) (hse : s.val < e.val) (hsn : s.val < n)
    (hI : inactive.val ≤ peaks.length) :
    range.range_layout peaks inactive backward s e ⦃ o => o ≠ none ⦄ := by
  unfold range.range_layout
  step*
  · exfalso
    obtain ⟨hf, hst⟩ := rh_first_holds peaks.val n s.val v hsn first.val
      (fun j h hj => first_post2 j h (Nat.zero_le _) hj) first_post3
    subst_vars
    have := last_post3 hf
    omega
  all_goals (split <;> split <;> step*)

/-- A `?` on an `ok_or` that broke out: the option was `None`. -/
theorem ok_or_break_none {α ε : Type _} (o : Option α) (r : core.result.Result α ε)
    (cf : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α)
    (res : core.result.Result Never ε)
    (post : match r with
      | .Ok v => cf = core.ops.control_flow.ControlFlow.Continue v
      | .Err e => cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e))
    (hp : ∀ v, r = .Ok v ↔ o = some v)
    (h : cf = core.ops.control_flow.ControlFlow.Break res) : o = none := by
  rcases r with v | e'
  · simp_all
  · rcases o with _ | w
    · rfl
    · have := (hp w).mpr rfl
      simp at this

theorem branch_ok_eq {T E : Type _} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

/-- A subtree that starts in the range has at most one sibling per level. -/
theorem sibsN_length_right (s e : Nat) : ∀ (n : Nat) (p : Std.U64) (f : Nat), s ≤ f →
    (sibsN law s e p n f).length ≤ n + 1 := by
  intro n
  induction n with
  | zero => intro p f _; unfold sibsN; split <;> simp
  | succ n ih =>
    intro p f hs
    have hp := Nat.two_pow_pos n
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    simp only [sibsN]
    split_ifs
    · simp
    · simp
    · simp only [List.length_append]
      by_cases he : e ≤ f + 2 ^ n
      · have h1 := ih (childrenN law p (n + 1)).1 f hs
        have h3 : (sibsN law s e (childrenN law p (n + 1)).2 n (f + 2 ^ n)).length = 1 := by
          cases n <;> (simp only [sibsN]; rw [ite_eq_left (Or.inl he)]; rfl)
        omega
      · rw [rh_sibsN_inside law s e _ n f hs (by omega)]
        have h1 := ih (childrenN law p (n + 1)).2 (f + 2 ^ n) (by omega)
        simp only [List.length_nil]; omega

/-- A subtree that ends in the range has at most one sibling per level. -/
theorem sibsN_length_left (s e : Nat) : ∀ (n : Nat) (p : Std.U64) (f : Nat), f + 2 ^ n ≤ e →
    (sibsN law s e p n f).length ≤ n + 1 := by
  intro n
  induction n with
  | zero => intro p f _; unfold sibsN; split <;> simp
  | succ n ih =>
    intro p f hs
    have hp := Nat.two_pow_pos n
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    simp only [sibsN]
    split_ifs
    · simp
    · simp
    · simp only [List.length_append]
      by_cases he : f + 2 ^ n ≤ s
      · have h1 := ih (childrenN law p (n + 1)).2 (f + 2 ^ n) (by omega)
        have h3 : (sibsN law s e (childrenN law p (n + 1)).1 n f).length = 1 := by
          cases n <;> (simp only [sibsN]; rw [ite_eq_left (Or.inr (by simpa using he))]; rfl)
        omega
      · rw [rh_sibsN_inside law s e _ n (f + 2 ^ n) (by omega) (by omega)]
        have h1 := ih (childrenN law p (n + 1)).1 f (by omega)
        simp only [List.length_nil]; omega

/-- A subtree has at most two siblings per level. -/
theorem sibsN_length_le (s e : Nat) : ∀ (n : Nat) (p : Std.U64) (f : Nat),
    (sibsN law s e p n f).length ≤ 2 * n + 1 := by
  intro n
  induction n with
  | zero => intro p f; unfold sibsN; split <;> simp
  | succ n ih =>
    intro p f
    have hp := Nat.two_pow_pos n
    simp only [sibsN]
    split_ifs
    · simp
    · simp
    · simp only [List.length_append]
      have h1 := ih (childrenN law p (n + 1)).1 f
      have h2 := ih (childrenN law p (n + 1)).2 (f + 2 ^ n)
      by_cases he : e ≤ f + 2 ^ n
      · have h3 : (sibsN law s e (childrenN law p (n + 1)).2 n (f + 2 ^ n)).length = 1 := by
          cases n <;> (simp only [sibsN]; rw [ite_eq_left (Or.inl he)]; rfl)
        omega
      · by_cases hs : f + 2 ^ n ≤ s
        · have h3 : (sibsN law s e (childrenN law p (n + 1)).1 n f).length = 1 := by
            cases n <;> (simp only [sibsN]; rw [ite_eq_left (Or.inr (by simpa using hs))]; rfl)
          omega
        · have h3 := sibsN_length_left law s e n (childrenN law p (n + 1)).1 f (by omega)
          have h4 := sibsN_length_right law s e n (childrenN law p (n + 1)).2 (f + 2 ^ n) (by omega)
          omega

/-- The siblings that a list of peaks reads. -/
noncomputable def peakSibs (s e : Nat) (ps : List element.Peak) : List (Std.U64 × Nat × Nat) :=
  ps.flatMap (fun pk => sibsN law s e pk.position pk.height.val pk.start.val)

/-- Peaks of heights below 64 read at most 128 siblings each. -/
theorem peakSibs_length_le (s e : Nat) : ∀ (ps : List element.Peak),
    (∀ pk ∈ ps, pk.height.val < 64) → (peakSibs law s e ps).length ≤ 128 * ps.length := by
  intro ps
  induction ps with
  | nil => intro _; simp [peakSibs]
  | cons pk ps ih =>
    intro h
    have h1 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have h2 := h pk List.mem_cons_self
    have h3 := sibsN_length_le law s e pk.height.val pk.position pk.start.val
    simp only [peakSibs, List.flatMap_cons, List.length_append, List.length_cons] at h1 ⊢
    omega

variable {E : Type _} {AE : merkle.formal.environment.proof.LeafBytes E}
  (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))

/-- A subtree rebuilt from cursor `c` reads exactly its siblings. -/
theorem rebuildN_cursor (s e : Nat) (els : List E) (sibs : List D) : ∀ (n : Nat) (p : Std.U64)
    (f c : Nat) (d : D) (c' : Nat), rebuildN law ae s e els sibs p n f c = some (d, c') →
    c' = c + (sibsN law s e p n f).length := by
  intro n
  induction n with
  | zero =>
    intro p f c d c' h
    rw [rebuildN] at h
    simp only [show ¬64 ≤ 0 by omega, ite_false, Nat.pow_zero, ite_true] at h
    simp only [sibsN]
    by_cases ho : e ≤ f ∨ f < s ∧ 1 ≤ s - f
    · rw [ite_eq_left ho] at h
      rw [ite_eq_left (by omega)]
      split at h
      · simp at h; simp [h.2]
      · simp at h
    · rw [ite_eq_right ho] at h
      rw [ite_eq_right (by omega)]
      split at h
      · simp at h; simp [h.2]
      · simp at h
  | succ n ih =>
    intro p f c d c' h
    have hp := Nat.two_pow_pos (n + 1)
    rw [rebuildN] at h
    split at h
    · simp at h
    by_cases ho : e ≤ f ∨ f < s ∧ 2 ^ (n + 1) ≤ s - f
    · rw [ite_eq_left ho] at h
      rw [sibsN, ite_eq_left (by omega)]
      split at h
      · simp at h; simp [h.2]
      · simp at h
    · rw [ite_eq_right ho, ite_eq_right (by omega)] at h
      rw [rh_sibsN_split law s e p n f (by omega)]
      simp only [Nat.add_sub_cancel] at h
      split at h
      · simp at h
      split at h
      · simp at h
      rename_i l c1 h1
      split at h
      · simp at h
      rename_i r c2 h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      have e1 := ih _ _ _ _ _ h1
      have e2 := ih _ _ _ _ _ h2
      omega

/-- The peaks `[k, last)` rebuilt from cursor `c` read exactly their siblings. -/
theorem rebuildPeaksN_cursor (s e : Nat) (els : List E) (sibs : List D) (peaks : List element.Peak)
    (last : Nat) (hl : last ≤ peaks.length) : ∀ (m k c : Nat) (ds : List D) (c' : Nat),
    last - k = m → rebuildPeaksN law ae s e els sibs peaks k last c = some (ds, c') →
    c' = c + (peakSibs law s e ((peaks.drop k).take (last - k))).length := by
  intro m
  induction m with
  | zero =>
    intro k c ds c' hm h
    rw [rebuildPeaksN, dite_eq_left (Or.inl (by omega))] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    simp [hm, peakSibs, h.2]
  | succ m ih =>
    intro k c ds c' hm h
    rw [rebuildPeaksN, dite_eq_right (by omega)] at h
    split at h
    · simp at h
    rename_i d c1 h1
    split at h
    · simp at h
    rename_i ds2 c2 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    have e1 := rebuildN_cursor law ae s e els sibs _ _ _ _ _ _ h1
    have e2 := ih _ _ _ _ (by omega) h2
    rw [List.drop_eq_getElem_cons (by omega), show last - k = (last - (k + 1)) + 1 by omega,
      List.take_succ_cons]
    simp only [peakSibs, List.flatMap_cons, List.length_append] at e2 ⊢
    omega

end Model

/-! ## The functions of the implementations -/

section Returns

variable {F H D E PT NT PHT : Type _}

/-- The functions of `Family` and `Hasher` that production's range verifier calls outside `Lawful`
return. -/
structure Returns (AI : assumed.AF F PT NT PHT) (HI : merkle.hasher.Hasher H F D PT NT PHT) :
    Prop where
  family : assumed.Assumed AI
  root_bagging : ∀ h, ∃ v, HI.root_bagging h = ok v
  empty : ∃ d, HI.commonware_cryptographyDigestInst.EMPTY = ok d

variable {AI : assumed.AF F PT NT PHT} {HI : merkle.hasher.Hasher H F D PT NT PHT}

theorem location_as_u64_eq (l : merkle.location.Location F) :
    merkle.location.Location.as_u64 AI.FamilyInst l = ok l.1 := by
  obtain ⟨i, u⟩ := l; rfl

@[local step] theorem position_deref.spec (p : merkle.position.Position F) :
    merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref AI.FamilyInst p ⦃ x => x = p.1 ⦄ := by
  obtain ⟨i, u⟩ := p; simp [merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref]

@[local step] theorem location_deref.spec (l : merkle.location.Location F) :
    merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref AI.FamilyInst l ⦃ x => x = l.1 ⦄ := by
  obtain ⟨i, u⟩ := l; simp [merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref]

theorem location_new_eq (v : Std.U64) :
    merkle.location.Location.new AI.FamilyInst v = @ok (merkle.location.Location F) (v, ()) := rfl

@[local step] theorem location_new.spec (v : Std.U64) :
    merkle.location.Location.new AI.FamilyInst v ⦃ x => x.1 = v ⦄ :=
  (Std.WP.spec_ok (p := fun x : merkle.location.Location F => x.1 = v) (v, ())).mpr rfl

theorem location_gt_eq (a b : merkle.location.Location F) :
    core.cmp.PartialOrd.gt.trait_default
      (merkle.location.Location.Insts.CoreCmpPartialOrdLocation AI.FamilyInst) a b =
      ok (decide (b.1.val < a.1.val)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [core.cmp.PartialOrd.gt.trait_default, core.cmp.PartialOrd.gt.default,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation.partial_cmp,
    merkle.location.Location.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.gt_body,
    core.cmp.PartialOrd.lt_body]
  exact compare_gt_iff_gt

@[local step] theorem location_add.spec (l : merkle.location.Location F) (x : Std.U64)
    (h : l.1.val + x.val ≤ Std.U64.max) :
    merkle.location.Location.Insts.CoreOpsArithAddU64Location.add AI.FamilyInst l x
      ⦃ r => r.1.val = l.1.val + x.val ⦄ := by
  obtain ⟨i, u⟩ := l
  unfold merkle.location.Location.Insts.CoreOpsArithAddU64Location.add
  step*

@[local step] theorem subtree_leaf_end.spec (t : merkle.proof.Subtree F) (hh : t.height.val < 64)
    (hs : t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) :
    merkle.proof.Subtree.leaf_end AI.FamilyInst t ⦃ r => r.1.val = t.leaf_start.1.val + 2 ^ t.height.val ⦄ := by
  unfold merkle.proof.Subtree.leaf_end
  step*

/-- A run of the iterator of peaks `it` of `AI.FamilyInst` that lists the peaks `ps`, the first starting at
location `s`, each where the one before it ends, with heights below 64. -/
inductive Run (AI : assumed.AF F PT NT PHT) : PT → Std.U64 → List element.Peak → Prop
  | done {it it' : PT} {s : Std.U64} : (NX AI.FamilyInst) it = ok (none, it') → Run AI it s []
  | step {it it' : PT} {s s' : Std.U64} {p : merkle.position.Position F} {h : Std.U32}
      {ps : List element.Peak} :
      (NX AI.FamilyInst) it = ok (some (p, h), it') → assumed.IsNode AI p h.val → h.val < 64 →
      s'.val = s.val + 2 ^ h.val → Run AI it' s' ps → Run AI it s ({ position := p.1, height := h, start := s } :: ps)

/-- The peaks of a run are nodes. -/
theorem Run.nodes {it : PT} {s : Std.U64} {ps : List element.Peak} (run : Run AI it s ps) :
    assumed.Nodes AI ps := by
  induction run with
  | done _ => intro pk h; simp at h
  | step _ node _ _ _ ih =>
    intro pk h
    rcases List.mem_cons.mp h with rfl | h
    · exact node
    · exact ih pk h

/-- The peaks the loop of `FamilyNodes::peaks` lists come from a run of the iterator. -/
theorem peaks_loop.spec_run :
    ∀ (m : Nat) (it : PT) (start : Std.U64) (peaks : alloc.vec.Vec element.Peak),
      peaks.length + m = 64 → assumed.Iter AI (m + 1) it →
      FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop AI it start peaks
        ⦃ o => ∀ l, o = some l → ∃ ps, l.val = peaks.val ++ ps ∧ Run AI it start ps ∧ l.val.length ≤ 64 ⦄ := by
  intro m
  induction m with
  | zero =>
    intro it start peaks hm iter
    rw [FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop]
    obtain ⟨o, it', ho, node, iter'⟩ := iter.next (by omega)
    simp only [ho, bind_ok]
    cases o with
    | none =>
      simp
      exact ⟨Run.done ho, by simp only [alloc.vec.Vec.length] at hm; omega⟩
    | some p =>
      obtain ⟨pos, h⟩ := p
      have : (alloc.vec.Vec.len peaks >= merkle.MAX_PINNED_NODES) = True := by
        simp [merkle.MAX_PINNED_NODES]; scalar_tac
      simp [this]
  | succ m ih =>
    intro it start peaks hm iter
    rw [FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks_loop]
    obtain ⟨o, it', ho, node, iter'⟩ := iter.next (by omega)
    simp only [ho, bind_ok]
    cases o with
    | none =>
      simp
      exact ⟨Run.done ho, by simp only [alloc.vec.Vec.length] at hm; omega⟩
    | some p =>
      obtain ⟨pos, h⟩ := p
      have hlt : ¬(alloc.vec.Vec.len peaks >= merkle.MAX_PINNED_NODES) := by
        simp [merkle.MAX_PINNED_NODES]; scalar_tac
      have iter' := iter' (by simp)
      simp [hlt]
      split
      · simp
      · step*
        · have := congrArg List.length peaks1_post
          simp only [List.length_append, List.length_singleton] at this
          simp only [alloc.vec.Vec.length] at *
          omega
        · obtain ⟨ps, hps, run, h64⟩ := o_post l ‹_›
          cases o1 with
          | none => simp_all
          | some z =>
            simp only at o1_post cf_post
            have hz : z = val := by
              have h2 := cf_post.symm.trans ‹cf = core.ops.control_flow.ControlFlow.Continue val›
              simpa using h2
            subst hz i1_post
            refine ⟨_ :: ps, by rw [hps, peaks1_post]; simp, Run.step ho (node _ _ rfl) (by omega) ?_ run, h64⟩
            rw [o1_post.2.1, i2_post]

theorem location_le_eq (a b : merkle.location.Location F) :
    core.cmp.PartialOrd.le.trait_default
      (merkle.location.Location.Insts.CoreCmpPartialOrdLocation AI.FamilyInst) a b =
      ok (decide (a.1.val ≤ b.1.val)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation.partial_cmp,
    merkle.location.Location.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.le_body]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, compare_lt_iff_lt]
  constructor <;> intro h <;> omega

theorem location_ge_eq (a b : merkle.location.Location F) :
    core.cmp.PartialOrd.ge.trait_default
      (merkle.location.Location.Insts.CoreCmpPartialOrdLocation AI.FamilyInst) a b =
      ok (decide (b.1.val ≤ a.1.val)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [core.cmp.PartialOrd.ge.trait_default, core.cmp.PartialOrd.ge.default,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation.partial_cmp,
    merkle.location.Location.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.ge_body]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, compare_gt_iff_gt]
  constructor <;> intro h <;> omega

theorem location_lt_eq (a b : merkle.location.Location F) :
    core.cmp.PartialOrd.lt.trait_default
      (merkle.location.Location.Insts.CoreCmpPartialOrdLocation AI.FamilyInst) a b =
      ok (decide (a.1.val < b.1.val)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation.partial_cmp,
    merkle.location.Location.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.gt_body,
    core.cmp.PartialOrd.lt_body]
  exact compare_lt_iff_lt

/-- The iterator over a vector starts at its first element. -/
theorem vec_into_iter_eq {α : Type _} (v : alloc.vec.Vec α) :
    SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter v =
      ok { slice := v.deref, i := 0 } := by
  with_unfolding_all rfl

/-- A range of locations is empty when its end is at or before its start. -/
theorem location_range_is_empty_eq (r : core.ops.range.Range (merkle.location.Location F)) :
    core.ops.range.Range.is_empty (merkle.location.Location.Insts.CoreCmpPartialOrdLocation AI.FamilyInst)
      (merkle.location.Location.Insts.CoreCmpPartialOrdLocation AI.FamilyInst) r =
      ok (decide (r.end.1.val ≤ r.start.1.val)) := by
  have h : (merkle.location.Location.Insts.CoreCmpPartialOrdLocation AI.FamilyInst).lt r.start r.end =
      ok (decide (r.start.1.val < r.end.1.val)) := by
    rw [← location_lt_eq (AI := AI)]
    with_unfolding_all rfl
  unfold core.ops.range.Range.is_empty
  rw [h]
  simp only [Std.bind_ok, ok.injEq]
  rw [Bool.eq_iff_iff]
  simp

variable (ret : Returns AI HI)

include ret in
/-- `Position::try_from` of a location: its position, whose peaks are nodes, if the location is
valid. -/
@[local step] theorem position_try_from.spec (l : merkle.location.Location F) :
    merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from AI.FamilyInst l ⦃ r =>
      match r with
      | .Ok p => AI.FamilyInst.location_to_position l = ok p ∧
          ∃ it, AI.FamilyInst.peaks p = ok it ∧ assumed.Iter AI 4096 it
      | .Err _ => True ⦄ := by
  obtain ⟨m, hm⟩ := ret.family.max_leaves
  unfold merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from
    merkle.location.Location.is_valid
  obtain ⟨i, u⟩ := l
  simp only [hm, location_as_u64_eq, Std.bind_ok]
  by_cases h : i.val ≤ m.1.val
  · obtain ⟨p, it, hp, hit, iter⟩ := ret.family.size (i, u) _ hm h
    simp [h, hp, hit, iter]
  · simp [h]

section Subtrees

variable {A : core.convert.AsRef D (Slice Std.U8)} {hasher : H}
  (law : Lawful (NI AI HI) A ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H))

/-- The family's children of a position are those of `FamilyNodes`. -/
theorem family_children_eq (p : Std.U64) (h : Std.U32) (h0 : h.val ≠ 0)
    (node : assumed.IsNode AI (p, ()) h.val) (lp rp : merkle.position.Position F)
    (hc : AI.FamilyInst.children (p, ()) h = ok (lp, rp)) : childrenN law p h.val = (lp.1, rp.1) := by
  rw [childrenN_eq]
  have e := children_eq law p h
  have e' := assumed.nodes_children_eq (HI := HI) { hasher, family := () } p h h0 node hc
  simpa using e.symm.trans e'

@[local step] theorem is_before.spec (t : merkle.proof.Subtree F)
    (r : core.ops.range.Range (merkle.location.Location F)) (hh : t.height.val < 64)
    (hs : t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) :
    merkle.proof.Subtree.is_before AI.FamilyInst t r ⦃ b =>
      b = decide (t.leaf_start.1.val + 2 ^ t.height.val ≤ r.start.1.val) ⦄ := by
  unfold merkle.proof.Subtree.is_before
  step with subtree_leaf_end.spec t hh hs as ⟨l, hl⟩
  rw [location_le_eq]; simp [hl]

@[local step] theorem is_outside.spec (t : merkle.proof.Subtree F)
    (r : core.ops.range.Range (merkle.location.Location F)) (hh : t.height.val < 64)
    (hs : t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) :
    merkle.proof.Subtree.is_outside AI.FamilyInst t r ⦃ b =>
      b = decide (r.end.1.val ≤ t.leaf_start.1.val ∨
        t.leaf_start.1.val + 2 ^ t.height.val ≤ r.start.1.val) ⦄ := by
  unfold merkle.proof.Subtree.is_outside
  step with is_before.spec t r hh hs as ⟨b, hb⟩
  split
  · simp_all
  · rw [location_ge_eq]; simp_all

@[local step] theorem is_inside.spec (t : merkle.proof.Subtree F)
    (r : core.ops.range.Range (merkle.location.Location F)) (hh : t.height.val < 64)
    (hs : t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) :
    merkle.proof.Subtree.is_inside AI.FamilyInst t r ⦃ b =>
      b = decide (r.start.1.val ≤ t.leaf_start.1.val ∧
        t.leaf_start.1.val + 2 ^ t.height.val ≤ r.end.1.val) ⦄ := by
  unfold merkle.proof.Subtree.is_inside
  rw [location_ge_eq]
  simp only [Std.bind_ok]
  split
  · step with subtree_leaf_end.spec t hh hs as ⟨l, hl⟩
    rw [location_le_eq]; simp_all
  · simp_all

include ret in
/-- `Subtree::children`, with the positions of `FamilyNodes`' children. -/
theorem subtree_children_pos (t : merkle.proof.Subtree F) (h : Nat)
    (node : assumed.IsNode AI t.pos (h + 1)) (hh : t.height.val = h + 1) (h64 : h + 1 < 64)
    (hs : t.leaf_start.1.val + 2 ^ (h + 1) ≤ Std.U64.max) :
    merkle.proof.Subtree.children AI.FamilyInst t ⦃ l r =>
      l.height.val = h ∧ r.height.val = h ∧ l.leaf_start.1.val = t.leaf_start.1.val ∧
      r.leaf_start.1.val = t.leaf_start.1.val + 2 ^ h ∧
      childrenN law t.pos.1 (h + 1) = (l.pos.1, r.pos.1) ∧
      assumed.IsNode AI l.pos h ∧ assumed.IsNode AI r.pos h ⦄ := by
  obtain ⟨lp, rp, hc, nl, nr⟩ := ret.family.children t.pos t.height h hh node
  have hcn := family_children_eq law t.pos.1 t.height (by omega) (by rw [hh]; exact node) lp rp (by
    obtain ⟨⟨p, u⟩, ht, ls⟩ := t; exact hc)
  unfold merkle.proof.Subtree.children
  rw [hc]
  simp only [Std.bind_ok]
  step*

set_option maxHeartbeats 2000000 in
include ret in
/-- `collect_siblings` appends the positions of the subtrees `sibsN` lists. -/
theorem collect_siblings.spec (s e : merkle.location.Location F) : ∀ (n : Nat)
    (t : merkle.proof.Subtree F) (out : alloc.vec.Vec (merkle.position.Position F)),
    assumed.IsNode AI t.pos n → t.height.val = n → n < 64 → t.leaf_start.1.val + 2 ^ n ≤ Std.U64.max →
    out.length + (sibsN law s.1.val e.1.val t.pos.1 n t.leaf_start.1.val).length ≤
      Std.Usize.max →
    merkle.proof.Subtree.collect_siblings AI.FamilyInst t { start := s, «end» := e } out ⦃ out' =>
      out'.val = out.val ++ (sibsN law s.1.val e.1.val t.pos.1 n t.leaf_start.1.val).map
        (fun q => ((q.1, ()) : merkle.position.Position F)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro t out node hh h64 hs hout
    unfold merkle.proof.Subtree.collect_siblings
    step with is_outside.spec t _ (by omega) (by rw [hh]; exact hs) as ⟨b, hb⟩
    split
    · have hb' : e.1.val ≤ t.leaf_start.1.val ∨ t.leaf_start.1.val + 1 ≤ s.1.val := by
        rw [hh] at hb; simp_all
      have hr : out.length < Std.Usize.max := by
        rw [sibsN, ite_eq_left hb'] at hout; simp only [List.length_singleton] at hout; omega
      step*
      rw [out'_post, sibsN, ite_eq_left hb']
      rfl
    · step with is_inside.spec t _ (by omega) (by rw [hh]; exact hs) as ⟨b1, hb1⟩
      split
      · simp_all [sibsN]
      · have : ¬ t.height > 0#u32 := by scalar_tac
        simp only [this, ite_false, WP.spec_ok]
        exfalso
        simp_all
  | succ n ih =>
    intro t out node hh h64 hs hout
    unfold merkle.proof.Subtree.collect_siblings
    step with is_outside.spec t _ (by omega) (by rw [hh]; exact hs) as ⟨b, hb⟩
    split
    · rw [hh] at hb
      have hb' : e.1.val ≤ t.leaf_start.1.val ∨ t.leaf_start.1.val + 2 ^ (n + 1) ≤ s.1.val := by
        simp_all
      have hr : out.length < Std.Usize.max := by
        rw [sibsN, ite_eq_left hb'] at hout; simp only [List.length_singleton] at hout; omega
      step*
      rw [out'_post, sibsN, ite_eq_left hb']
      rfl
    · step with is_inside.spec t _ (by omega) (by rw [hh]; exact hs) as ⟨b1, hb1⟩
      split
      · rw [hh] at hb hb1
        simp only [sibsN]
        simp_all
      · have hnb : ¬(e.1.val ≤ t.leaf_start.1.val ∨
            t.leaf_start.1.val + 2 ^ (n + 1) ≤ s.1.val) := by
          rw [hh] at hb; simp_all
        have hni : ¬(s.1.val ≤ t.leaf_start.1.val ∧
            t.leaf_start.1.val + 2 ^ (n + 1) ≤ e.1.val) := by
          rw [hh] at hb1; simp_all
        have : t.height > 0#u32 := by scalar_tac
        simp only [this, ite_true]
        step with subtree_children_pos ret law t n node hh h64 hs
          as ⟨l, r, hl1, hr1, hl2, hr2, hc, nl, nr⟩
        have hp := Nat.pow_succ 2 n
        have hle := hout
        rw [sibsN, ite_eq_right hnb, ite_eq_right hni, hc, List.length_append, ← hl2] at hle
        simp only at hle
        have hlo : out.length + (sibsN law s.1.val e.1.val l.pos.1 n l.leaf_start.1.val).length ≤
            Std.Usize.max := by omega
        have hls : l.leaf_start.1.val + 2 ^ n ≤ Std.U64.max := by omega
        step with ih l out nl hl1 (by omega) hls hlo as ⟨out1, ho1⟩
        step with ih r out1 nr hr1 (by omega) (by omega) (by
          have := congrArg List.length ho1
          simp only [List.length_append, List.length_map] at this
          rw [hr2, ← hl2]
          simp only [alloc.vec.Vec.length] at *
          omega) as ⟨out2, ho2⟩
        rw [ho2, ho1, sibsN, ite_eq_right hnb, ite_eq_right hni, hc, hl2, hr2]
        simp

set_option maxHeartbeats 2000000 in
include ret in
/-- The walk over the overlapping peaks of `RangePlan::new` collects their siblings in order. -/
theorem new_loop1.spec (l l1 : merkle.location.Location F) : ∀ (m : Nat)
    (iter : core.slice.iter.Iter (merkle.proof.Subtree F))
    (siblings : alloc.vec.Vec (merkle.position.Position F)),
    iter.slice.length - iter.i = m →
    (∀ t ∈ iter.slice.val.drop iter.i, assumed.IsNode AI t.pos t.height.val ∧ t.height.val < 64 ∧
      t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) →
    siblings.length + ((iter.slice.val.drop iter.i).flatMap (fun t =>
      sibsN law l.1.val l1.1.val t.pos.1 t.height.val t.leaf_start.1.val)).length ≤
      Std.Usize.max →
    merkle.proof.RangePlan.new_loop1 AI.FamilyInst iter l l1 siblings ⦃ r =>
      r.val = siblings.val ++ ((iter.slice.val.drop iter.i).flatMap (fun t =>
        sibsN law l.1.val l1.1.val t.pos.1 t.height.val t.leaf_start.1.val)).map
        (fun q => ((q.1, ()) : merkle.position.Position F)) ⦄ := by
  intro m
  induction m with
  | zero =>
    intro iter siblings hm _ _
    rw [merkle.proof.RangePlan.new_loop1]
    step as ⟨o, iter1, ho, _, _⟩
    have hnone : (iter.slice.val)[iter.i]? = none := by
      rw [List.getElem?_eq_none]; simp only [Slice.length] at hm; omega
    rw [ho, hnone]
    have : iter.slice.val.drop iter.i = [] := by
      apply List.drop_eq_nil_of_le; simp only [Slice.length] at hm; omega
    simp [this]
  | succ m ih =>
    intro iter siblings hm hsub hroom
    rw [merkle.proof.RangePlan.new_loop1]
    step as ⟨o, iter1, ho, hs1, hi1⟩
    have hlt : iter.i < iter.slice.val.length := by simp only [Slice.length] at hm; omega
    have hsome : (iter.slice.val)[iter.i]? = some iter.slice.val[iter.i] :=
      List.getElem?_eq_getElem hlt
    rw [ho, hsome]
    simp only
    have hd : iter.slice.val.drop iter.i = iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hd] at hsub hroom
    simp only [List.flatMap_cons, List.length_append] at hroom
    obtain ⟨node, h64, hfit⟩ := hsub _ List.mem_cons_self
    step with collect_siblings.spec ret law l l1 _ iter.slice.val[iter.i] siblings node rfl h64 hfit
      (by omega) as ⟨s1, hs1'⟩
    have hi1' : iter1.i = iter.i + 1 := by rw [hi1]; simp [Slice.length, hlt]
    step with ih iter1 s1 (by rw [hs1, hi1']; simp only [Slice.length] at hm ⊢; omega)
      (by rw [hs1, hi1']; exact fun t ht => hsub t (List.mem_cons_of_mem _ ht))
      (by
        rw [hs1, hi1']
        have := congrArg List.length hs1'
        simp only [List.length_append, List.length_map] at this
        simp only [alloc.vec.Vec.length] at *
        omega) as ⟨r, hr⟩
    rw [hr, hs1', hs1, hi1']
    conv_rhs => rw [List.drop_eq_getElem_cons hlt]
    simp only [List.flatMap_cons, List.map_append, List.append_assoc]

end Subtrees

/-- The subtree of a peak. -/
def toSub (pk : element.Peak) : merkle.proof.Subtree F :=
  { pos := (pk.position, ()), height := pk.height, leaf_start := (pk.start, ()) }

set_option maxHeartbeats 2000000 in
/-- The walk over the peaks of `RangePlan::new` sorts a run of peaks into those before the range,
those overlapping it and those after it. -/
theorem new_loop0.spec {it : PT} {s : Std.U64} {ps : List element.Peak} (run : Run AI it s ps) :
    ∀ (l l1 : merkle.location.Location F) (before overlapping : alloc.vec.Vec (merkle.proof.Subtree F))
      (after : alloc.vec.Vec (merkle.position.Position F)) (leaf_start : merkle.location.Location F),
      leaf_start.1 = s →
      before.length + overlapping.length + after.length + ps.length ≤ 64 →
      merkle.proof.RangePlan.new_loop0 AI.FamilyInst it l l1 before overlapping after leaf_start ⦃ r =>
        r.1.val = before.val ++ (ps.filter (IsBefore l.1.val)).map toSub ∧
        r.2.1.val = overlapping.val ++ (ps.filter (IsOver l.1.val l1.1.val)).map toSub ∧
        r.2.2.val = after.val ++ (ps.filter (IsAfter l.1.val l1.1.val)).map
          (fun pk => ((pk.position, ()) : merkle.position.Position F)) ⦄ := by
  induction run with
  | done ho =>
    intro l l1 before overlapping after leaf_start _ _
    rw [merkle.proof.RangePlan.new_loop0]
    simp [ho]
  | @step it it' s s' p h ps ho node h64 hs' run ih =>
    intro l l1 before overlapping after leaf_start hls hlen
    rw [merkle.proof.RangePlan.new_loop0]
    simp only [ho, Std.bind_ok]
    have hfit : s.val + 2 ^ h.val ≤ Std.U64.max := by rw [← hs']; scalar_tac
    step with subtree_leaf_end.spec { pos := p, height := h, leaf_start } h64
      (by rw [hls]; exact hfit) as ⟨le, hle⟩
    have hle' : le.1 = s' := by
      apply UScalar.eq_of_val_eq; rw [hle, hs', hls]
    step with is_before.spec { pos := p, height := h, leaf_start } { start := l, «end» := l1 } h64
      (by rw [hls]; exact hfit) as ⟨b, hb⟩
    simp only [List.length_cons] at hlen
    have hp : ({ pos := p, height := h, leaf_start } : merkle.proof.Subtree F) =
        toSub { position := p.1, height := h, start := s } := by
      obtain ⟨pp, u⟩ := p; obtain ⟨ls, u'⟩ := leaf_start; simp only at hls; subst hls; rfl
    split
    · step as ⟨v, hv⟩
      step with ih l l1 v overlapping after le hle' (by simp only [alloc.vec.Vec.length] at *; simp [hv]; omega)
      simp_all [IsBefore, IsOver, IsAfter, List.filter_cons]
    · rw [location_ge_eq]
      simp only [Std.bind_ok]
      split
      · step as ⟨v, hv⟩
        step with ih l l1 before overlapping v le hle' (by simp only [alloc.vec.Vec.length] at *; simp [hv]; omega)
        simp_all [IsBefore, IsOver, IsAfter, List.filter_cons]
      · step as ⟨v, hv⟩
        step with ih l l1 before v after le hle' (by simp only [alloc.vec.Vec.length] at *; simp [hv]; omega)
        simp_all [IsBefore, IsOver, IsAfter, List.filter_cons]

/-- Every peak is before, overlapping or after a range. -/
theorem filters_length (s e : Nat) : ∀ (ps : List element.Peak),
    (ps.filter (IsBefore s)).length + (ps.filter (IsOver s e)).length +
      (ps.filter (IsAfter s e)).length = ps.length := by
  intro ps
  induction ps with
  | nil => simp
  | cons pk ps ih =>
    have hO : IsOver s e pk = (!IsBefore s pk && decide (pk.start.val < e)) := rfl
    have hA : IsAfter s e pk = (!IsBefore s pk && decide (e ≤ pk.start.val)) := rfl
    by_cases he : e ≤ pk.start.val
    · have he2 : ¬pk.start.val < e := by omega
      cases hb : IsBefore s pk <;> simp [List.filter_cons, hO, hA, hb, he, he2] <;> omega
    · have he2 : pk.start.val < e := by omega
      cases hb : IsBefore s pk <;> simp [List.filter_cons, hO, hA, hb, he, he2] <;> omega

theorem validFrom_mem : ∀ (ps : List element.Peak) (x n : Nat), ValidFrom ps x n →
    ∀ pk ∈ ps, x ≤ pk.start.val ∧ pk.height.val < 64 ∧
      pk.start.val + 2 ^ pk.height.val ≤ Std.U64.max := by
  intro ps
  induction ps with
  | nil => intro x n _ pk h; simp at h
  | cons q ps ih =>
    intro x n h pk hm
    obtain ⟨h1, h2, h3, hr⟩ := h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨by omega, h2, by omega⟩
    · obtain ⟨a, b, d⟩ := ih _ _ hr pk hm
      have := Nat.two_pow_pos q.height.val
      exact ⟨by omega, b, d⟩

/-- Some peak overlaps a nonempty range of locations within the leaves. -/
theorem exists_over : ∀ (ps : List element.Peak) (x n s e : Nat), ValidFrom ps x n →
    x ≤ s → s < n → s < e → ∃ pk ∈ ps, IsOver s e pk = true := by
  intro ps
  induction ps with
  | nil => intro x n s e h hx hs _; simp [ValidFrom] at h; omega
  | cons pk ps ih =>
    intro x n s e h hx hs hse
    obtain ⟨h1, h2, h3, hr⟩ := h
    by_cases hb : pk.start.val + 2 ^ pk.height.val ≤ s
    · obtain ⟨q, hq, hq'⟩ := ih _ _ s e hr (by omega) hs hse
      exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩
    · exact ⟨pk, List.mem_cons_self, by simp [IsOver, IsBefore, hb]; omega⟩

section Plan

variable {A : core.convert.AsRef D (Slice Std.U8)} {hasher : H}
  (law : Lawful (NI AI HI) A ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H))

include ret in
/-- A leaf count at which `FamilyNodes::peaks` lists peaks is a valid size, and the family's
iterator of peaks at it runs through those peaks. -/
theorem peaks_some_run (v : Std.U64) (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI
      { hasher, family := () } v = ok (some l)) :
    ∃ size it, merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from AI.FamilyInst (v, ()) =
      ok (.Ok size) ∧ AI.FamilyInst.peaks size = ok it ∧ Run AI it 0#u64 l.val ∧ l.val.length ≤ 64 := by
  unfold FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks at hp
  obtain ⟨r, hr, post⟩ := spec_exists (position_try_from.spec ret (v, ()))
  rw [location_new_eq, Std.bind_ok, hr] at hp
  cases r with
  | Err e => simp at hp
  | Ok size =>
  obtain ⟨-, it, hit, iter⟩ := post
  simp only [Std.bind_ok, core.result.Result.ok_Ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch_some, hit] at hp
  have h := peaks_loop.spec_run 64 it 0#u64 (alloc.vec.Vec.new _) (by simp)
    (iter.mono (by omega))
  rw [hp, Std.WP.spec_ok] at h
  obtain ⟨ps, hps, run, h64⟩ := h l rfl
  refine ⟨size, it, hr, hit, ?_, h64⟩
  simpa [hps] using run

set_option maxHeartbeats 4000000 in
include ret in
/-- `RangePlan::new` of a nonempty range within a leaf count at which `FamilyNodes::peaks` lists
peaks sorts those peaks around the range and collects the siblings `sibsN` lists. -/
theorem range_plan_new.spec (v s e : Std.U64) (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI
      { hasher, family := () } v = ok (some l))
    (valid : ValidFrom l.val 0 v.val) (small : l.length ≤ 64)
    (hse : s.val < e.val) (hev : e.val ≤ v.val) :
    merkle.proof.RangePlan.new AI.FamilyInst (v, ()) { start := (s, ()), «end» := (e, ()) } ⦃ r =>
      ∃ plan, r = .Ok plan ∧ plan.leaves = (v, ()) ∧
        plan.range = { start := (s, ()), «end» := (e, ()) } ∧
        plan.before.val = (l.val.filter (IsBefore s.val)).map toSub ∧
        plan.overlapping.val = (l.val.filter (IsOver s.val e.val)).map toSub ∧
        plan.after.val = (l.val.filter (IsAfter s.val e.val)).map
          (fun pk => ((pk.position, ()) : merkle.position.Position F)) ∧
        plan.siblings.val = ((l.val.filter (IsOver s.val e.val)).flatMap (fun pk =>
          sibsN law s.val e.val pk.position pk.height.val pk.start.val)).map
          (fun q => ((q.1, ()) : merkle.position.Position F)) ⦄ := by
  obtain ⟨size, it, htf, hit, run, -⟩ := peaks_some_run ret v l hp
  have hfl := filters_length s.val e.val l.val
  unfold merkle.proof.RangePlan.new
  rw [location_range_is_empty_eq]
  simp only [Std.bind_ok, show ¬(e.val ≤ s.val) by omega, decide_false, Bool.false_eq_true,
    ite_false]
  rw [location_gt_eq]
  simp only [Std.bind_ok, show ¬(v.val < e.val) by omega, decide_false, Bool.false_eq_true,
    ite_false, htf, core.result.Result.Insts.CoreOpsTry.branch, location_new_eq, hit]
  step with new_loop0.spec run (s, ()) (e, ()) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
    (alloc.vec.Vec.new _) (0#u64, ()) rfl (by simp only [alloc.vec.Vec.length] at small; simp; omega)
    as ⟨before, overlapping, after, hb, ho, ha⟩
  simp only [alloc.vec.Vec.new, List.nil_append] at hb ho ha
  obtain ⟨pk, hpk, hov⟩ := exists_over l.val 0 v.val s.val e.val valid (by omega) (by omega) hse
  have hne : overlapping.val ≠ [] := by
    rw [ho]; simp [alloc.vec.Vec.new]
    exact ⟨pk, hpk, hov⟩
  step*
  · rw [b2_post]; intro h; apply hne
    simpa [alloc.vec.Vec.length] using h
  · rw [vec_into_iter_eq]
    simp only [Std.bind_ok]
    set iter1 : core.slice.iter.Iter (merkle.proof.Subtree F) := { slice := overlapping.deref, i := 0 }
      with hiter
    have hd : iter1.slice.val.drop iter1.i = (l.val.filter (IsOver s.val e.val)).map toSub := by
      rw [hiter]; simp only [List.drop_zero, deref_val, ho]; simp
    step with new_loop1.spec ret law (s, ()) (e, ()) _ iter1 (alloc.vec.Vec.new _) rfl
      (by
        rw [hd]
        intro t ht
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
        obtain ⟨_, h1, h2⟩ := validFrom_mem l.val 0 v.val valid q (List.mem_filter.mp hq).1
        exact ⟨run.nodes q (List.mem_filter.mp hq).1, h1, h2⟩)
      (by
        rw [hd]
        have h1 := peakSibs_length_le law s.val e.val (l.val.filter (IsOver s.val e.val))
          (fun q hq => (validFrom_mem l.val 0 v.val valid q (List.mem_filter.mp hq).1).2.1)
        have h2 := List.length_filter_le (IsOver s.val e.val) l.val
        have h3 : (List.map (toSub (F := F)) (l.val.filter (IsOver s.val e.val))).flatMap (fun t =>
            sibsN law s.val e.val t.pos.1 t.height.val t.leaf_start.1.val) =
            peakSibs law s.val e.val (l.val.filter (IsOver s.val e.val)) := by
          simp [peakSibs, List.flatMap_map, toSub]
        have hU : 65536 ≤ Std.Usize.max := by scalar_tac
        have hv : (alloc.vec.Vec.new (merkle.position.Position F)).length = 0 := by simp
        simp only [alloc.vec.Vec.length] at small
        rw [h3, hv]
        omega) as ⟨sibs, hsibs⟩
    refine ⟨_, rfl, rfl, rfl, by simpa using hb, by simpa using ho, by simpa using ha, ?_⟩
    simp only
    rw [hsibs, hd]
    simp [List.flatMap_map, toSub]

/-- Whether a bagging is backward. -/
def backwardOf : merkle.Bagging → Bool
  | .ForwardFold => false
  | .BackwardFold => true

/-- `Blueprint::from_plan` splits the peaks before the range at the number it folds and those after
it at the number it lists. -/
theorem from_plan.spec (plan : merkle.proof.RangePlan F) (I : Std.Usize) (bagging : merkle.Bagging)
    (hI : I.val ≤ plan.before.length + plan.overlapping.length + plan.after.length)
    (small : plan.before.length + plan.overlapping.length + plan.after.length ≤ 64) :
    merkle.proof.Blueprint.from_plan AI.FamilyInst plan I bagging ⦃ r => ∃ bp, r = .Ok bp ∧
      bp.range = plan.range ∧ bp.siblings = plan.siblings ∧ bp.range_peaks = plan.overlapping ∧
      bp.fold_prefix.val = plan.before.val.take
        (if backwardOf bagging then min I.val plan.before.length else plan.before.length) ∧
      bp.prefix_active_peaks.val = plan.before.val.drop
        (if backwardOf bagging then min I.val plan.before.length else plan.before.length) ∧
      bp.after_peaks.val = plan.after.val.take
        (if backwardOf bagging then
          min (I.val - (plan.before.length + plan.overlapping.length)) plan.after.length
        else plan.after.length) ∧
      bp.suffix_peaks.val = plan.after.val.drop
        (if backwardOf bagging then
          min (I.val - (plan.before.length + plan.overlapping.length)) plan.after.length
        else plan.after.length) ⦄ := by
  unfold merkle.proof.Blueprint.from_plan
  simp only [alloc.vec.Vec.length] at hI small
  cases bagging
  · step*
    refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
    simp_all [alloc.vec.Vec.length, backwardOf]
  · step*
    refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
    simp only [backwardOf, ite_true]
    simp only [core.cmp.impls.OrdUsize.min] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [prefix_active_peaks_post1]; congr 1; split_ifs <;> simp [Nat.min_def] <;> (try intro) <;> scalar_tac
    · rw [prefix_active_peaks_post]; congr 1; split_ifs <;> simp [Nat.min_def] <;> (try intro) <;> scalar_tac
    · rw [suffix_peaks_post1]; congr 1; split_ifs <;> simp [Nat.min_def, x_post, first_after_post] <;> (try intro) <;> scalar_tac
    · rw [suffix_peaks_post]; congr 1; split_ifs <;> simp [Nat.min_def, x_post, first_after_post] <;> (try intro) <;> scalar_tac

end Plan

end Returns

/-! ## Reading the elements -/

section Digest

variable {F H D E PT NT PHT : Type _} {AI : assumed.AF F PT NT PHT}
  {HI : merkle.hasher.Hasher H F D PT NT PHT}

/-- The iterator `it` yields exactly the elements `l`. -/
inductive Yields {II : Type _} (I : core.iter.traits.iterator.Iterator II E) : II → List E → Prop
  | done {it it' : II} : I.next it = ok (none, it') → Yields I it []
  | step {it it' : II} {e : E} {l : List E} :
      I.next it = ok (some e, it') → Yields I it' l → Yields I it (e :: l)

/-- An iterator over a slice yields the rest of the slice. -/
theorem yields_slice (s : Slice E) : ∀ (m i : Nat), s.val.length - i = m →
    Yields (core.iter.traits.iterator.IteratorSliceIter E) { slice := s, i } (s.val.drop i) := by
  intro m
  induction m with
  | zero =>
    intro i hm
    rw [List.drop_of_length_le (by omega)]
    refine .done (it' := { slice := s, i }) ?_
    have h : ¬ i < s.len.val := by simp; omega
    simp only [core.slice.iter.IteratorSliceIter.next, h, Aeneas.dite_false]
  | succ m ih =>
    intro i hm
    have h : i < s.val.length := by omega
    rw [List.drop_eq_getElem_cons h]
    refine .step (it' := { slice := s, i := i + 1 }) ?_ (ih (i + 1) (by omega))
    have h' : i < s.len.val := by simpa using h
    simp only [core.slice.iter.IteratorSliceIter.next, h', Aeneas.dite_true]
    rfl

/-- The elements of the range `[s, e)` before location `f`. -/
def readN (s e f : Nat) : Nat := min (max f s) e - s

variable {A : core.convert.AsRef D (Slice Std.U8)} {hasher : H}
  (law : Lawful (NI AI HI) A ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H))
  (ret : Returns AI HI)

/-- The hasher's leaf digest is that of `FamilyNodes`. -/
theorem hasher_leaf_eq (p : merkle.position.Position F) (b : Slice Std.U8) :
    HI.leaf_digest hasher p b = ok (leafF law p.1 b) := by
  have h := leaf_eq law p.1 b
  simp only [merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.leaf_digest,
    merkle.position.Position.new, Std.bind_ok] at h
  exact h

/-- The hasher's node digest is that of `FamilyNodes`. -/
theorem hasher_node_eq (p : merkle.position.Position F) (a b : D) :
    HI.node_digest hasher p a b = ok (nodeF law p.1 a b) := by
  have h := node_eq law p.1 a b
  simp only [merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.node_digest,
    merkle.position.Position.new, Std.bind_ok] at h
  exact h

variable {AE : merkle.formal.environment.proof.LeafBytes E}
  (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))
  {II : Type _} (I : core.iter.traits.iterator.Iterator II E) (LB : merkle.proof.LeafBytes E)
  (lb : ∀ v scr, ∃ scr', LB.as_bytes v scr = ok (elemF ae v, scr'))

/-- `rebuildN` of a subtree outside the range. -/
theorem rebuildN_out (s e : Nat) (els : List E) (sibs : List D) (p : Std.U64) (n f c : Nat)
    (h64 : n < 64) (ho : e ≤ f ∨ f + 2 ^ n ≤ s) :
    rebuildN law ae s e els sibs p n f c =
      if h : c < sibs.length then some (sibs[c], c + 1) else none := by
  have hp := Nat.two_pow_pos n
  rw [rebuildN, ite_eq_right (by omega), ite_eq_left (by omega)]

/-- `rebuildN` of a leaf in the range. -/
theorem rebuildN_leaf (s e : Nat) (els : List E) (sibs : List D) (p : Std.U64) (f c : Nat)
    (ho : ¬(e ≤ f ∨ f + 1 ≤ s)) (h : f - s < els.length) :
    rebuildN law ae s e els sibs p 0 f c = some (leafF law p (elemF ae els[f - s]), c) := by
  rw [rebuildN, ite_eq_right (by omega), ite_eq_right (by simp only [Nat.pow_zero]; omega), ite_eq_left rfl,
    dite_eq_left h]

/-- `rebuildN` of an inner node over the range. -/
theorem rebuildN_node (s e : Nat) (els : List E) (sibs : List D) (p : Std.U64) (n f c : Nat)
    (h64 : n + 1 < 64) (hs : f + 2 ^ (n + 1) ≤ Std.U64.max) (ho : ¬(e ≤ f ∨ f + 2 ^ (n + 1) ≤ s)) :
    rebuildN law ae s e els sibs p (n + 1) f c =
      match rebuildN law ae s e els sibs (childrenN law p (n + 1)).1 n f c with
      | none => none
      | some (l, c1) =>
        match rebuildN law ae s e els sibs (childrenN law p (n + 1)).2 n (f + 2 ^ n) c1 with
        | none => none
        | some (r, c2) => some (nodeF law p l r, c2) := by
  have hp := Nat.two_pow_pos n
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  rw [rebuildN, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by simp only [Nat.add_sub_cancel]; omega)]
  simp only [Nat.add_sub_cancel]
  rcases rebuildN law ae s e els sibs (childrenN law p (n + 1)).1 n f c with _ | ⟨l, c1⟩
  · rfl
  · simp only
    rcases rebuildN law ae s e els sibs (childrenN law p (n + 1)).2 n (f + 2 ^ n) c1 with _ | ⟨r, c2⟩ <;>
      rfl

theorem branch_err_eq {T ε : Type _} (e : ε) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T ε) =
      ok (.Break (.Err e)) := rfl

theorem from_residual_err_eq {T ε : Type _} (e : ε) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame ε) (.Err e) =
        ok (.Err (core.convert.FromSame.from e)) := by
  obtain ⟨o, ho, hp⟩ := spec_exists
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec T
      (core.convert.FromSame ε) e _ rfl)
  rw [ho, hp]

/-- What a reconstruction returns: the digest and cursor of `o`, with the elements `rest` left in the
iterator, or an error if `o` is `none`. -/
def Agrees (rest : List E) (o : Option (D × Nat))
    (res : core.result.Result D merkle.proof.ReconstructionError) (it' : II) (c' : Std.Usize) : Prop :=
  match o with
  | some (d, k) => res = .Ok d ∧ c'.val = k ∧ Yields I it' rest
  | none => ∃ e, res = .Err e

/-- `slice.get(i)` is the entry at `i`, if any. -/
theorem slice_get_eq {α : Type _} (s : Slice α) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok s.val[i.val]? := by
  with_unfolding_all rfl

include lb in
/-- A subtree outside the range takes its digest from the siblings. -/
theorem reconstruct_outside (r : core.ops.range.Range (merkle.location.Location F))
    (els : List E) (sibs : Slice D) (n : Nat)
    (t : merkle.proof.Subtree F) (it : II) (c : Std.Usize) (scr : alloc.vec.Vec Std.U8)
    (hh : t.height.val = n) (h64 : n < 64) (hs : t.leaf_start.1.val + 2 ^ n ≤ Std.U64.max)
    (hse : r.start.1.val ≤ r.end.1.val)
    (ho : r.end.1.val ≤ t.leaf_start.1.val ∨ t.leaf_start.1.val + 2 ^ n ≤ r.start.1.val)
    (hy : Yields I it (els.drop (readN r.start.1.val r.end.1.val t.leaf_start.1.val))) :
    ∃ res it' c' scr', merkle.proof.Subtree.reconstruct_digest AI.FamilyInst HI I LB t hasher r it sibs c none
        scr = ok (res, it', c', none, scr') ∧
      Agrees I (els.drop (readN r.start.1.val r.end.1.val (t.leaf_start.1.val + 2 ^ n)))
        (rebuildN law ae r.start.1.val r.end.1.val els sibs.val t.pos.1 n t.leaf_start.1.val c.val)
        res it' c' := by
  obtain ⟨b, hb, hbp⟩ := spec_exists (is_outside.spec t r (by omega) (by rw [hh]; exact hs))
  have hp := Nat.two_pow_pos n
  rw [hh, decide_eq_true ho] at hbp
  subst hbp
  have hr : readN r.start.1.val r.end.1.val (t.leaf_start.1.val + 2 ^ n) =
      readN r.start.1.val r.end.1.val t.leaf_start.1.val := by
    simp only [readN]; omega
  rw [merkle.proof.Subtree.reconstruct_digest, hb, rebuildN_out law ae _ _ _ _ _ _ _ _ h64 ho, hr]
  simp only [Std.bind_ok, ite_true, slice_get_eq, core.option.OptionShared0T.copied_eq]
  by_cases hc : c.val < sibs.val.length
  · rw [List.getElem?_eq_getElem hc, dite_eq_left hc]
    obtain ⟨c1, hc1, hc1p⟩ := spec_exists (Std.Usize.add_spec (x := c) (y := 1#usize) (by scalar_tac))
    simp only [hc1, Std.bind_ok]
    exact ⟨_, _, _, _, rfl, rfl, by simpa using hc1p, hy⟩
  · rw [List.getElem?_eq_none (by omega), dite_eq_right hc]
    exact ⟨_, _, _, _, rfl, _, rfl⟩

set_option maxHeartbeats 4000000 in
include ret lb in
/-- Production's `Subtree::reconstruct_digest`, without collection, computes `rebuildN`, as
`range::rebuild` does, when its iterator yields the elements of the range from the subtree's first
location on: it returns the digest and the next cursor, and leaves the elements after the subtree. -/
theorem reconstruct_digest_eq (r : core.ops.range.Range (merkle.location.Location F))
    (els : List E) (hels : r.start.1.val + els.length = r.end.1.val) (sibs : Slice D) : ∀ (n : Nat)
    (t : merkle.proof.Subtree F) (it : II) (c : Std.Usize) (scr : alloc.vec.Vec Std.U8),
    assumed.IsNode AI t.pos n → t.height.val = n → n < 64 →
    t.leaf_start.1.val + 2 ^ n ≤ Std.U64.max →
    Yields I it (els.drop (readN r.start.1.val r.end.1.val t.leaf_start.1.val)) →
    ∃ res it' c' scr', merkle.proof.Subtree.reconstruct_digest AI.FamilyInst HI I LB t hasher r it sibs c none
        scr = ok (res, it', c', none, scr') ∧
      Agrees I (els.drop (readN r.start.1.val r.end.1.val (t.leaf_start.1.val + 2 ^ n)))
        (rebuildN law ae r.start.1.val r.end.1.val els sibs.val t.pos.1 n t.leaf_start.1.val c.val)
        res it' c' := by
  intro n
  induction n with
  | zero =>
    intro t it c scr node hh h64 hs hy
    by_cases ho : r.end.1.val ≤ t.leaf_start.1.val ∨ t.leaf_start.1.val + 2 ^ 0 ≤ r.start.1.val
    · exact reconstruct_outside law ae I LB lb r els sibs 0 t it c scr hh h64 hs (by omega) ho hy
    obtain ⟨b, hb, hbp⟩ := spec_exists (is_outside.spec t r (by omega) (by rw [hh]; exact hs))
    rw [hh, decide_eq_false ho] at hbp
    subst hbp
    rw [Nat.pow_zero] at ho hs ⊢
    have hz : t.height = 0#u32 := by scalar_tac
    have hlt : t.leaf_start.1.val - r.start.1.val < els.length := by omega
    rw [show readN r.start.1.val r.end.1.val t.leaf_start.1.val =
      t.leaf_start.1.val - r.start.1.val by simp only [readN]; omega,
      List.drop_eq_getElem_cons hlt] at hy
    cases hy with
    | step h1 h2 =>
    rename_i it1
    obtain ⟨scr1, hscr⟩ := lb els[t.leaf_start.1.val - r.start.1.val] scr
    rw [merkle.proof.Subtree.reconstruct_digest, hb, 
      rebuildN_leaf law ae _ _ _ _ _ _ _ ho hlt,
      show readN r.start.1.val r.end.1.val (t.leaf_start.1.val + 1) =
        t.leaf_start.1.val - r.start.1.val + 1 by simp only [readN]; omega]
    simp only [Std.bind_ok, hz, ite_true, h1, uncurry_apply_pair, Bool.false_eq_true, ite_false,
      core.option.Option.ok_or_some, branch_ok_eq, hscr, hasher_leaf_eq law]
    exact ⟨_, _, _, _, rfl, rfl, rfl, h2⟩
  | succ n ih =>
    intro t it c scr node hh h64 hs hy
    by_cases ho : r.end.1.val ≤ t.leaf_start.1.val ∨
        t.leaf_start.1.val + 2 ^ (n + 1) ≤ r.start.1.val
    · exact reconstruct_outside law ae I LB lb r els sibs (n + 1) t it c scr hh h64 hs (by omega) ho
        hy
    obtain ⟨b, hb, hbp⟩ := spec_exists (is_outside.spec t r (by omega) (by rw [hh]; exact hs))
    rw [hh, decide_eq_false ho] at hbp
    subst hbp
    have hp := Nat.two_pow_pos n
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have hz : ¬t.height = 0#u32 := by intro h; rw [h] at hh; simp at hh
    obtain ⟨⟨tl, tr⟩, hch, hl1, hr1, hl2, hr2, hc, nl, nr⟩ :=
      spec_exists (subtree_children_pos ret law t n node hh h64 hs)
    obtain ⟨res1, it1, c1, scr1, e1, a1⟩ := ih tl it c scr nl hl1 (by omega) (by omega)
      (by rw [hl2]; exact hy)
    rw [merkle.proof.Subtree.reconstruct_digest, hb, 
      rebuildN_node law ae _ _ _ _ _ _ _ _ h64 hs ho, hc]
    rw [hl2] at a1
    simp only [Std.bind_ok, Bool.false_eq_true, ite_false, hz, hch, e1, uncurry_apply_pair]
    revert a1
    cases rebuildN law ae r.start.1.val r.end.1.val els sibs.val tl.pos.1 n t.leaf_start.1.val
        c.val with
    | none =>
      rintro ⟨e, rfl⟩
      simp only [branch_err_eq, from_residual_err_eq, Std.bind_ok]
      exact ⟨_, _, _, _, rfl, _, rfl⟩
    | some v =>
      obtain ⟨dl, k1⟩ := v
      rintro ⟨rfl, rfl, hy1⟩
      obtain ⟨res2, it2, c2, scr2, e2, a2⟩ := ih tr it1 c1 scr1 nr hr1 (by omega) (by omega)
        (by rw [hr2]; exact hy1)
      rw [hr2] at a2
      simp only [branch_ok_eq, Std.bind_ok, uncurry_apply_pair, e2]
      revert a2
      cases rebuildN law ae r.start.1.val r.end.1.val els sibs.val tr.pos.1 n
          (t.leaf_start.1.val + 2 ^ n) c1.val with
      | none =>
        rintro ⟨e, rfl⟩
        simp only [branch_err_eq, from_residual_err_eq, Std.bind_ok]
        exact ⟨_, _, _, _, rfl, _, rfl⟩
      | some v =>
        obtain ⟨dr, k2⟩ := v
        rintro ⟨rfl, rfl, hy2⟩
        simp only [branch_ok_eq, Std.bind_ok, uncurry_apply_pair, hasher_node_eq law]
        exact ⟨_, _, _, _, rfl, rfl, rfl, by rw [h2, ← Nat.add_assoc]; exact hy2⟩

end Digest

/-! ## The peak buffer -/

section Loops

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.proof.Proof.reconstruct_root_inner.closure_1

variable {F H D E T4 PT NT PHT II : Type _} {AI : assumed.AF F PT NT PHT}
  {HI : merkle.hasher.Hasher H F D PT NT PHT} (DI : commonware_cryptography.Digest D)
  (LB : merkle.proof.LeafBytes E) (IInst : core.iter.traits.collect.IntoIterator T4 E II)
  (EInst : core.iter.traits.exact_size.ExactSizeIterator II E)

/-- The first `k` entries of the buffer `a` are `l`. -/
def Holds (a : Std.Array D 64#usize) (k : Std.Usize) (l : List D) : Prop :=
  k.val = l.length ∧ a.val.take l.length = l

/-- Pushing a digest into the buffer. -/
theorem push_eq (a : Std.Array D 64#usize) (k : Std.Usize) (l : List D) (x : D) (h : Holds a k l)
    (hl : l.length < 64) :
    ∃ a1 k1, merkle.proof.Proof.reconstruct_root_inner.closure_1.Insts.CoreOpsFunctionFnMutTupleDTuple.call_mut
        AI.FamilyInst DI HI LB IInst EInst (a, k) x =
          ok ((), (a1, k1), (fun c => (c.1, k)), (fun c => (a, c.2))) ∧
      Holds a1 k1 (l ++ [x]) := by
  obtain ⟨h1, h2⟩ := h
  have hal : a.val.length = 64 := by simp
  obtain ⟨a1, ha1, ha1p⟩ := spec_exists (Array.update_spec a k x (by scalar_tac))
  obtain ⟨k1, hk1, hk1p⟩ := spec_exists (Std.Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
  refine ⟨a1, k1, ?_, ?_, ?_⟩
  · unfold merkle.proof.Proof.reconstruct_root_inner.closure_1.Insts.CoreOpsFunctionFnMutTupleDTuple.call_mut
    simp only [uncurry_apply_pair, ha1, hk1, Std.bind_ok]
  · rw [hk1p, h1]; simp
  · rw [ha1p, Array.set_val_eq, h1, List.length_append, List.length_singleton,
      List.take_add_one, List.take_set_of_le (by omega), h2]
    simp [hal, hl]

/-- The buffer's prefix as a slice. -/
theorem prefix_eq (a : Std.Array D 64#usize) (k : Std.Usize) (l : List D) (h : Holds a k l)
    (hl : l.length ≤ 64) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice D)) a { «end» := k } = ok s ∧ s.val = l := by
  obtain ⟨h1, h2⟩ := h
  have hal : a.val.length = 64 := by simp
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
  have hle : (k : Nat) ≤ a.to_slice.length := by
    simp only [Std.Array.to_slice, Slice.length]; simpa [h1] using hl
  simp only [UScalar.le_equiv] at *
  rw [ite_eq_left (by simpa using hle)]
  refine ⟨_, rfl, ?_⟩
  simp only [Std.Array.to_slice, List.slice, List.drop_zero, h1, Nat.sub_zero]
  simpa using h2

/-! ## The loops over listed digests -/

/-- A zip of slice iterators yields the pair at its index. -/
theorem zip_next_some {α β : Type _} (xs : Slice α) (ys : Slice β) (i : Nat) (h : i < xs.val.length)
    (h' : i < ys.val.length) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter α) (core.iter.traits.iterator.IteratorSliceIter β)
      { a := { slice := xs, i }, b := { slice := ys, i }, index := 0#usize, len := 0#usize } =
      ok (some (xs.val[i], ys.val[i]),
        { a := { slice := xs, i := i + 1 }, b := { slice := ys, i := i + 1 }, index := 0#usize, len := 0#usize }) := by
  have h1 : i < xs.len.val := by simpa using h
  have h2 : i < ys.len.val := by simpa using h'
  simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.IteratorSliceIter.next, h1, h2, Aeneas.dite_true, Std.bind_ok, uncurry_apply_pair]
  rfl

/-- A finished zip of slice iterators yields nothing. -/
theorem zip_next_none {α β : Type _} (xs : Slice α) (ys : Slice β) (i : Nat)
    (h : ¬i < xs.val.length) :
    ∃ z, core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter α) (core.iter.traits.iterator.IteratorSliceIter β)
      { a := { slice := xs, i }, b := { slice := ys, i }, index := 0#usize, len := 0#usize } = ok (none, z) := by
  have h1 : ¬i < xs.len.val := by simpa using h
  simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.IteratorSliceIter.next, h1, Aeneas.dite_false, Std.bind_ok, uncurry_apply_pair]
  exact ⟨_, rfl⟩

set_option maxHeartbeats 1000000 in
/-- The digests listed before the range are pushed in order. -/
theorem loop0_eq (xs : Slice (merkle.proof.Subtree F)) (ys : Slice D)
    (hlen : xs.val.length = ys.val.length) : ∀ (m i : Nat) (a : Std.Array D 64#usize) (k : Std.Usize)
    (l : List D) (back : Std.Array D 64#usize → Std.Array D 64#usize)
    (back1 : Std.Usize → Std.Usize)
    (back2 : Option (alloc.vec.Vec ((merkle.position.Position F) × D)) →
      Option (alloc.vec.Vec ((merkle.position.Position F) × D))),
    ys.val.length - i = m → Holds a k l → l.length + m ≤ 64 → (∀ x, back x = x) →
    (∀ x, back1 x = x) →
    ∃ a' k' b b1 b2, merkle.proof.Proof.reconstruct_root_inner_loop0 AI.FamilyInst DI HI LB IInst EInst
        { a := { slice := xs, i }, b := { slice := ys, i }, index := 0#usize, len := 0#usize } back back1 back2 none a k =
          ok (none, a', k', b, b1, b2) ∧
      Holds a' k' (l ++ ys.val.drop i) ∧ (∀ x, b x = x) ∧ (∀ x, b1 x = x) := by
  intro m
  induction m with
  | zero =>
    intro i a k l back back1 back2 hm hh hl hb hb1
    obtain ⟨z, hz⟩ := zip_next_none xs ys i (by omega)
    rw [merkle.proof.Proof.reconstruct_root_inner_loop0, hz]
    simp only [Std.bind_ok, uncurry_apply_pair]
    exact ⟨_, _, _, _, _, rfl, by rw [List.drop_of_length_le (by omega)]; simpa using hh, hb, hb1⟩
  | succ m ih =>
    intro i a k l back back1 back2 hm hh hl hb hb1
    have hi : i < ys.val.length := by omega
    obtain ⟨a1, k1, he, hh1⟩ := push_eq (AI := AI) (HI := HI) DI LB IInst EInst a k l ys.val[i] hh
      (by omega)
    rw [merkle.proof.Proof.reconstruct_root_inner_loop0, zip_next_some xs ys i (by omega) hi]
    simp only [Std.bind_ok, uncurry_apply_pair, he]
    obtain ⟨a', k', b, b1, b2, h1, h2, h3, h4⟩ := ih (i + 1) a1 k1 (l ++ [ys.val[i]])
      (fun x => back x) (fun x => back1 x) (fun _ => back2 none) (by omega) hh1 (by simp; omega) hb hb1
    refine ⟨a', k', b, b1, b2, h1, ?_, h3, h4⟩
    rw [List.drop_eq_getElem_cons hi]
    simpa using h2

set_option maxHeartbeats 1000000 in
/-- The digests listed before the range are pushed in order, after a leading accumulator. -/
theorem loop2_eq (xs : Slice (merkle.proof.Subtree F)) (ys : Slice D)
    (hlen : xs.val.length = ys.val.length) : ∀ (m i : Nat) (a : Std.Array D 64#usize) (k : Std.Usize)
    (l : List D) (back : Std.Array D 64#usize → Std.Array D 64#usize)
    (back1 : Std.Usize → Std.Usize)
    (back2 : Option (alloc.vec.Vec ((merkle.position.Position F) × D)) →
      Option (alloc.vec.Vec ((merkle.position.Position F) × D))),
    ys.val.length - i = m → Holds a k l → l.length + m ≤ 64 → (∀ x, back x = x) →
    (∀ x, back1 x = x) →
    ∃ a' k' b b1 b2, merkle.proof.Proof.reconstruct_root_inner_loop2 AI.FamilyInst DI HI LB IInst EInst
        { a := { slice := xs, i }, b := { slice := ys, i }, index := 0#usize, len := 0#usize } back back1 back2 none a k =
          ok (none, a', k', b, b1, b2) ∧
      Holds a' k' (l ++ ys.val.drop i) ∧ (∀ x, b x = x) ∧ (∀ x, b1 x = x) := by
  intro m
  induction m with
  | zero =>
    intro i a k l back back1 back2 hm hh hl hb hb1
    obtain ⟨z, hz⟩ := zip_next_none xs ys i (by omega)
    rw [merkle.proof.Proof.reconstruct_root_inner_loop2, hz]
    simp only [Std.bind_ok, uncurry_apply_pair]
    exact ⟨_, _, _, _, _, rfl, by rw [List.drop_of_length_le (by omega)]; simpa using hh, hb, hb1⟩
  | succ m ih =>
    intro i a k l back back1 back2 hm hh hl hb hb1
    have hi : i < ys.val.length := by omega
    obtain ⟨a1, k1, he, hh1⟩ := push_eq (AI := AI) (HI := HI) DI LB IInst EInst a k l ys.val[i] hh
      (by omega)
    rw [merkle.proof.Proof.reconstruct_root_inner_loop2, zip_next_some xs ys i (by omega) hi]
    simp only [Std.bind_ok, uncurry_apply_pair, he]
    obtain ⟨a', k', b, b1, b2, h1, h2, h3, h4⟩ := ih (i + 1) a1 k1 (l ++ [ys.val[i]])
      (fun x => back x) (fun x => back1 x) (fun _ => back2 none) (by omega) hh1 (by simp; omega) hb hb1
    refine ⟨a', k', b, b1, b2, h1, ?_, h3, h4⟩
    rw [List.drop_eq_getElem_cons hi]
    simpa using h2

set_option maxHeartbeats 1000000 in
/-- The digests listed after the range are pushed in order. -/
theorem loop1_loop0_eq (xs : Slice (merkle.position.Position F)) (ys : Slice D)
    (hlen : xs.val.length = ys.val.length) : ∀ (m i : Nat) (a : Std.Array D 64#usize) (k : Std.Usize)
    (l : List D) (back : Std.Array D 64#usize → Std.Array D 64#usize)
    (back1 : Std.Usize → Std.Usize)
    (back2 : Option (alloc.vec.Vec ((merkle.position.Position F) × D)) →
      Option (alloc.vec.Vec ((merkle.position.Position F) × D))),
    ys.val.length - i = m → Holds a k l → l.length + m ≤ 64 → (∀ x, back x = x) →
    (∀ x, back1 x = x) →
    ∃ a' k' b b1 b2, merkle.proof.Proof.reconstruct_root_inner_loop1_loop0 AI.FamilyInst DI HI LB IInst EInst
        { a := { slice := xs, i }, b := { slice := ys, i }, index := 0#usize, len := 0#usize } back back1 back2 none a k =
          ok (none, a', k', b, b1, b2) ∧
      Holds a' k' (l ++ ys.val.drop i) ∧ (∀ x, b x = x) ∧ (∀ x, b1 x = x) := by
  intro m
  induction m with
  | zero =>
    intro i a k l back back1 back2 hm hh hl hb hb1
    obtain ⟨z, hz⟩ := zip_next_none xs ys i (by omega)
    rw [merkle.proof.Proof.reconstruct_root_inner_loop1_loop0, hz]
    simp only [Std.bind_ok, uncurry_apply_pair]
    exact ⟨_, _, _, _, _, rfl, by rw [List.drop_of_length_le (by omega)]; simpa using hh, hb, hb1⟩
  | succ m ih =>
    intro i a k l back back1 back2 hm hh hl hb hb1
    have hi : i < ys.val.length := by omega
    obtain ⟨a1, k1, he, hh1⟩ := push_eq (AI := AI) (HI := HI) DI LB IInst EInst a k l ys.val[i] hh
      (by omega)
    rw [merkle.proof.Proof.reconstruct_root_inner_loop1_loop0, zip_next_some xs ys i (by omega) hi]
    simp only [Std.bind_ok, uncurry_apply_pair, he]
    obtain ⟨a', k', b, b1, b2, h1, h2, h3, h4⟩ := ih (i + 1) a1 k1 (l ++ [ys.val[i]])
      (fun x => back x) (fun x => back1 x) (fun _ => back2 none) (by omega) hh1 (by simp; omega) hb hb1
    refine ⟨a', k', b, b1, b2, h1, ?_, h3, h4⟩
    rw [List.drop_eq_getElem_cons hi]
    simpa using h2

set_option maxHeartbeats 1000000 in
/-- The digests listed after the range are pushed in order, with a leading accumulator. -/
theorem loop3_loop0_eq (xs : Slice (merkle.position.Position F)) (ys : Slice D)
    (hlen : xs.val.length = ys.val.length) : ∀ (m i : Nat) (a : Std.Array D 64#usize) (k : Std.Usize)
    (l : List D) (back : Std.Array D 64#usize → Std.Array D 64#usize)
    (back1 : Std.Usize → Std.Usize)
    (back2 : Option (alloc.vec.Vec ((merkle.position.Position F) × D)) →
      Option (alloc.vec.Vec ((merkle.position.Position F) × D))),
    ys.val.length - i = m → Holds a k l → l.length + m ≤ 64 → (∀ x, back x = x) →
    (∀ x, back1 x = x) →
    ∃ a' k' b b1 b2, merkle.proof.Proof.reconstruct_root_inner_loop3_loop0 AI.FamilyInst DI HI LB IInst EInst
        { a := { slice := xs, i }, b := { slice := ys, i }, index := 0#usize, len := 0#usize } back back1 back2 none a k =
          ok (none, a', k', b, b1, b2) ∧
      Holds a' k' (l ++ ys.val.drop i) ∧ (∀ x, b x = x) ∧ (∀ x, b1 x = x) := by
  intro m
  induction m with
  | zero =>
    intro i a k l back back1 back2 hm hh hl hb hb1
    obtain ⟨z, hz⟩ := zip_next_none xs ys i (by omega)
    rw [merkle.proof.Proof.reconstruct_root_inner_loop3_loop0, hz]
    simp only [Std.bind_ok, uncurry_apply_pair]
    exact ⟨_, _, _, _, _, rfl, by rw [List.drop_of_length_le (by omega)]; simpa using hh, hb, hb1⟩
  | succ m ih =>
    intro i a k l back back1 back2 hm hh hl hb hb1
    have hi : i < ys.val.length := by omega
    obtain ⟨a1, k1, he, hh1⟩ := push_eq (AI := AI) (HI := HI) DI LB IInst EInst a k l ys.val[i] hh
      (by omega)
    rw [merkle.proof.Proof.reconstruct_root_inner_loop3_loop0, zip_next_some xs ys i (by omega) hi]
    simp only [Std.bind_ok, uncurry_apply_pair, he]
    obtain ⟨a', k', b, b1, b2, h1, h2, h3, h4⟩ := ih (i + 1) a1 k1 (l ++ [ys.val[i]])
      (fun x => back x) (fun x => back1 x) (fun _ => back2 none) (by omega) hh1 (by simp; omega) hb hb1
    refine ⟨a', k', b, b1, b2, h1, ?_, h3, h4⟩
    rw [List.drop_eq_getElem_cons hi]
    simpa using h2

end Loops

/-! ## The loop over the overlapping peaks -/

section Overlap

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.proof.Proof.reconstruct_root_inner.closure_1

/-- The iterator over a slice starts at its first element. -/
theorem slice_iter_eq {α : Type _} (s : Slice α) :
    core.slice.Slice.iter s = ok { slice := s, i := 0 } := by
  with_unfolding_all rfl

/-- `Option::ok_or` as a value. -/
theorem ok_or_eq {T ε : Type _} (x : Option T) (e : ε) :
    core.option.Option.ok_or x e = ok (match x with | some v => .Ok v | none => .Err e) := by
  cases x <;> simp [core.option.Option.ok_or]

/-- The zip of a slice iterator with a slice. -/
theorem zip_eq {α β : Type _} (i : core.slice.iter.Iter α) (s : Slice β) :
    core.iter.traits.iterator.Iterator.zip.trait_default
      (core.iter.traits.iterator.IteratorSliceIter α)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter β) i s =
      ok { a := i, b := { slice := s, i := 0 }, index := 0#usize, len := 0#usize } := by
  have hs : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s =
      ok { slice := s, i := 0 } := rfl
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default, hs, Std.bind_ok]

theorem iter_next_some {α : Type _} (s : Slice α) (i : Nat) (h : i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next { slice := s, i } =
      ok (some s.val[i], { slice := s, i := i + 1 }) := by
  have h' : i < s.len.val := by simpa using h
  simp only [core.slice.iter.IteratorSliceIter.next, h', Aeneas.dite_true]
  rfl

theorem iter_next_none {α : Type _} (s : Slice α) (i : Nat) (h : ¬i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next { slice := s, i } = ok (none, { slice := s, i }) := by
  have h' : ¬i < s.len.val := by simpa using h
  simp only [core.slice.iter.IteratorSliceIter.next, h', Aeneas.dite_false]

variable {F H E T4 PT NT PHT II : Type _} {D : Type} {AI : assumed.AF F PT NT PHT}
  {HI : merkle.hasher.Hasher H F D PT NT PHT} (DI : commonware_cryptography.Digest D)
  (LB : merkle.proof.LeafBytes E) (IInst : core.iter.traits.collect.IntoIterator T4 E II)
  (EInst : core.iter.traits.exact_size.ExactSizeIterator II E)

/-- The number of entries production folds oldest first is `foldCountN`. -/
theorem inactive_eq (bp : merkle.proof.Blueprint F) (I : Std.Usize) :
    ∃ t, merkle.proof.Blueprint.inactive_peaks_after_prefix_fold AI.FamilyInst bp I = ok t ∧
      t.val = foldCountN bp.fold_prefix.val.length I.val := by
  obtain ⟨t, h1, h2⟩ := spec_exists (show merkle.proof.Blueprint.inactive_peaks_after_prefix_fold AI.FamilyInst
      bp I ⦃ t => t.val = foldCountN bp.fold_prefix.val.length I.val ⦄ by
    unfold merkle.proof.Blueprint.inactive_peaks_after_prefix_fold
    have hlen : bp.fold_prefix.len.val = bp.fold_prefix.val.length := by simp
    have hI := I.hBounds
    by_cases h0 : bp.fold_prefix.val.length = 0
    · step*
      all_goals first
        | exact absurd (b_post.mpr h0) ‹¬b = true›
        | simp only [foldCountN, h0, ite_true]
    · step*
      all_goals simp only [hlen] at *
      all_goals first
        | exact absurd (b_post.mp ‹b = true›) h0
        | (scalar_tac; done)
        | (simp only [foldCountN, h0, ite_false]; split_ifs <;> scalar_tac))
  exact ⟨t, h1, h2⟩

variable {A : core.convert.AsRef D (Slice Std.U8)} {hasher : H}
  (law : Lawful (NI AI HI) A ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H))
  (ret : Returns AI HI) {AE : merkle.formal.environment.proof.LeafBytes E}
  (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))
  (lb : ∀ v scr, ∃ scr', LB.as_bytes v scr = ok (elemF ae v, scr'))
  (hroot : ∀ (leaves : merkle.location.Location F) (toFold committed : Std.Usize) (peaks : Slice D),
    peaks.val ≠ [] →
    HI.root_with_folded_peaks (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter D)
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT D) hasher
      leaves toFold committed peaks =
        ok ((foldPeaksN law peaks.val toFold.val).map (commitF law leaves.1 committed)))

set_option maxHeartbeats 4000000 in
include ret lb hroot in
/-- Production rebuilds the overlapping peaks as `rebuildPeaksN` does, pushes the digests listed after
them, and returns the root of the buffer when every element and digest was read. -/
theorem loop1_eq (r : core.ops.range.Range (merkle.location.Location F))
    (els : List E) (hels : r.start.1.val + els.length = r.end.1.val) (sibs after : Slice D)
    (peaks : List element.Peak) (first last n : Nat) (hl : last ≤ peaks.length)
    (nodes : assumed.Nodes AI peaks) (os : alloc.vec.Vec (merkle.proof.Subtree F))
    (hos : os.val = ((peaks.drop first).take (last - first)).map toSub)
    (hend : ∀ x, ValidFrom (peaks.drop last) x n → r.end.1.val ≤ x) (hn : n ≤ Std.U64.max)
    (leaves l1 : merkle.location.Location F) (I : Std.Usize)
    (v v1 v4 : alloc.vec.Vec (merkle.proof.Subtree F))
    (v2 v3 v5 : alloc.vec.Vec (merkle.position.Position F)) (suffix : Option D)
    (hafter : v2.val.length = after.val.length) : ∀ (m k x : Nat) (it : II) (c : Std.Usize)
    (scr : alloc.vec.Vec Std.U8) (a : Std.Array D 64#usize) (i : Std.Usize) (l : List D)
    (back back2 : Std.Array D 64#usize → Std.Array D 64#usize)
    (back1 back3 : Std.Usize → Std.Usize)
    (back4 : Option (alloc.vec.Vec ((merkle.position.Position F) × D)) →
      Option (alloc.vec.Vec ((merkle.position.Position F) × D))),
    last - k = m → first ≤ k → k ≤ last → ValidFrom (peaks.drop k) x n →
    Yields EInst.iteratorInst it (els.drop (readN r.start.1.val r.end.1.val x)) →
    Holds a i l → l.length + m + after.val.length + suffix.toList.length ≤ 64 →
    (l ≠ [] ∨ k < last) →
    (∀ x, back x = x) → (∀ x, back1 x = x) → (∀ x, back2 x = x) → (∀ x, back3 x = x) →
    ∃ res col, merkle.proof.Proof.reconstruct_root_inner_loop1 AI.FamilyInst DI HI LB IInst EInst
        back back1 { slice := os.deref, i := k - first } back2 back3 back4 leaves I hasher it none l1
        r v v1 v2 v3 v4 v5 after suffix sibs a i c scr = ok (res, col) ∧
      ∀ ra, res = .Ok ra ↔ ∃ ds c', rebuildPeaksN law ae r.start.1.val r.end.1.val els sibs.val peaks
          k last c.val = some (ds, c') ∧ c' = sibs.val.length ∧
        (foldPeaksN law (l ++ ds ++ after.val ++ suffix.toList) (foldCountN v.val.length I.val)).map
          (commitF law leaves.1 I) = some ra := by
  have hosl : os.deref.val.length = last - first := by
    rw [deref_val, hos]; simp; omega
  intro m
  induction m with
  | zero =>
    intro k x it c scr a i l back back2 back1 back3 back4 hm hf hkl hv hy hh hroom hne hb hb1 hb2 hb3
    have hk : k = last := by omega
    subst hk
    have hr : readN r.start.1.val r.end.1.val x = els.length := by
      have := hend x hv
      simp only [readN]; omega
    rw [hr, List.drop_length] at hy
    cases hy with
    | done hnext =>
    rename_i it1
    obtain ⟨a1, i1, b5, b6, b7, he1, hh1, hb5, hb6⟩ := loop1_loop0_eq (AI := AI) (HI := HI) DI LB IInst
      EInst v2.deref after (by rw [deref_val]; exact hafter) _ 0 a i l (fun a => a) (fun i => i) back4
      rfl hh (by omega) (fun _ => rfl) (fun _ => rfl)
    rw [List.drop_zero] at hh1
    rw [merkle.proof.Proof.reconstruct_root_inner_loop1, iter_next_none _ _ (by omega),
      rebuildPeaksN, dite_eq_left (Or.inl (le_refl _))]
    simp only [Std.bind_ok, uncurry_apply_pair, slice_iter_eq, zip_eq, he1]
    -- The trailing accumulator, if any, is pushed last.
    rcases suffix with _ | digest
    rotate_left
    have hroom1 : l.length + after.val.length < 64 := by
      simp only [Option.toList, List.length_singleton] at hroom; omega
    obtain ⟨a2, i2, he2, hh2⟩ := push_eq (AI := AI) (HI := HI) DI LB IInst EInst a1 i1 _ digest hh1
      (by simp only [List.length_append]; omega)
    change Holds a2 i2 (l ++ after.val ++ (some digest).toList) at hh2
    simp only [he2, Std.bind_ok, uncurry_apply_pair]
    rotate_left
    have hh2 : Holds a1 i1 (l ++ after.val ++ (none : Option D).toList) := by simpa using hh1
    rename' a1 => a2, i1 => i2
    all_goals
      simp only [Std.bind_ok, uncurry_apply_pair, hnext, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
        ite_false]
      by_cases hc : c.val = sibs.val.length
      · have hc' : (c != sibs.len) = false := by
          simp only [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; rw [hc]; simp
        obtain ⟨t, ht, htp⟩ := inactive_eq (AI := AI) (bp := ⟨l1, r, v, v1, v2, v3, v4, v5⟩) I
        obtain ⟨s3, hs3, hs3p⟩ := prefix_eq a2 i2 _ hh2
          (by simp only [List.length_append]; omega)
        have hne' : s3.val ≠ [] := by
          rw [hs3p]
          rcases hne with h | h
          · simp [h]
          · omega
        simp only [hc', Bool.false_eq_true, ite_false, ht, Std.bind_ok, hb, hb1, hb2, hb3, hb5, hb6,
          hs3, hroot leaves t I s3 hne', hs3p, htp, ok_or_eq]
        refine ⟨_, _, rfl, fun ra => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · intro h
          exact ⟨[], _, ⟨rfl, rfl⟩, hc, by
            rw [List.append_nil]
            split at h
            · rename_i heq
              simp only [core.result.Result.Ok.injEq] at h
              rw [heq, h]
            · simp at h⟩
        · rintro ⟨ds, c', ⟨rfl, rfl⟩, -, h⟩
          rw [List.append_nil] at h
          rw [h]
      · have hc' : (c != sibs.len) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h; apply hc; rw [h]; simp
        simp only [hc', ite_true]
        refine ⟨_, _, rfl, fun ra => ?_⟩
        simp only [reduceCtorEq, false_iff]
        rintro ⟨ds, c', h, h', -⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact hc (h.2.trans h')
  | succ m ih =>
    intro k x it c scr a i l back back2 back1 back3 back4 hm hf hkl hv hy hh hroom hne hb hb1 hb2 hb3
    have hkp : k < peaks.length := by omega
    have hk : k < last := by omega
    rw [List.drop_eq_getElem_cons hkp] at hv
    obtain ⟨hv1, hv2, hv3, hv4⟩ := hv
    have hget : os.deref.val[k - first]'(by omega) = toSub peaks[k] := by
      simp only [deref_val, hos, List.getElem_map, List.getElem_take, List.getElem_drop]
      congr 2; omega
    obtain ⟨res1, it1, c1, scr1, e1, a1⟩ := reconstruct_digest_eq law ret ae EInst.iteratorInst LB lb r
      els hels sibs _ (toSub peaks[k]) it c scr (nodes _ (List.getElem_mem hkp)) rfl hv2 (by simp only [toSub]; omega)
      (by simp only [toSub]; rw [hv1]; exact hy)
    rw [merkle.proof.Proof.reconstruct_root_inner_loop1, iter_next_some _ _ (by omega), hget,
      rebuildPeaksN, dite_eq_right (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair, e1]
    simp only [toSub] at a1
    revert a1
    cases rebuildN law ae r.start.1.val r.end.1.val els sibs.val peaks[k].position peaks[k].height.val
        peaks[k].start.val c.val with
    | none =>
      rintro ⟨e, rfl⟩
      simp only [branch_err_eq, from_residual_err_eq, Std.bind_ok]
      exact ⟨_, _, rfl, fun ra => by simp⟩
    | some w =>
      obtain ⟨d0, k1⟩ := w
      rintro ⟨rfl, rfl, hy1⟩
      obtain ⟨a2, i2, he2, hh2⟩ := push_eq (AI := AI) (HI := HI) DI LB IInst EInst a i l d0 hh (by omega)
      simp only [branch_ok_eq, Std.bind_ok, he2, uncurry_apply_pair]
      obtain ⟨res, col, h1, h2⟩ := ih (k + 1) (x + 2 ^ peaks[k].height.val) it1 c1 scr1 a2 i2
        (l ++ [d0]) back (fun x => back2 x) back1 (fun x => back3 x) (fun _ => back4 none) (by omega)
        (by omega) (by omega) hv4 (by rw [← hv1]; exact hy1) hh2 (by simp; omega) (Or.inl (by simp)) hb
        hb1 hb2 hb3
      rw [show k + 1 - first = k - first + 1 by omega] at h1
      refine ⟨res, col, h1, fun ra => (h2 ra).trans ?_⟩
      constructor
      · rintro ⟨ds, c', h3, h4, h5⟩
        rw [h3]
        exact ⟨d0 :: ds, c', rfl, h4, by simpa using h5⟩
      · rintro ⟨ds, c', h3, h4, h5⟩
        split at h3
        · simp at h3
        · rename_i ds2 c2 h6
          simp only [Option.some.injEq, Prod.mk.injEq] at h3
          obtain ⟨rfl, rfl⟩ := h3
          exact ⟨ds2, c2, h6, h4, by simpa using h5⟩

set_option maxHeartbeats 4000000 in
include ret lb hroot in
/-- Production rebuilds the overlapping peaks as `rebuildPeaksN` does, pushes the digests listed after
them, and returns the root of the buffer when every element and digest was read. -/
theorem loop3_eq (r : core.ops.range.Range (merkle.location.Location F))
    (els : List E) (hels : r.start.1.val + els.length = r.end.1.val) (sibs after : Slice D)
    (peaks : List element.Peak) (first last n : Nat) (hl : last ≤ peaks.length)
    (nodes : assumed.Nodes AI peaks) (os : alloc.vec.Vec (merkle.proof.Subtree F))
    (hos : os.val = ((peaks.drop first).take (last - first)).map toSub)
    (hend : ∀ x, ValidFrom (peaks.drop last) x n → r.end.1.val ≤ x) (hn : n ≤ Std.U64.max)
    (leaves l1 : merkle.location.Location F) (I : Std.Usize)
    (v v1 v4 : alloc.vec.Vec (merkle.proof.Subtree F))
    (v2 v3 v5 : alloc.vec.Vec (merkle.position.Position F)) (suffix : Option D)
    (hafter : v2.val.length = after.val.length)
    (a0 : Std.Array D 64#usize) (i0 j0 : Std.Usize) (a0' : Std.Array D 64#usize) : ∀ (m k x : Nat) (it : II) (c : Std.Usize)
    (scr : alloc.vec.Vec Std.U8) (a : Std.Array D 64#usize) (i : Std.Usize) (l : List D)
    (back back2 : Std.Array D 64#usize → Std.Array D 64#usize)
    (back1 back3 : Std.Usize → Std.Usize)
    (back4 : Option (alloc.vec.Vec ((merkle.position.Position F) × D)) →
      Option (alloc.vec.Vec ((merkle.position.Position F) × D))),
    last - k = m → first ≤ k → k ≤ last → ValidFrom (peaks.drop k) x n →
    Yields EInst.iteratorInst it (els.drop (readN r.start.1.val r.end.1.val x)) →
    Holds a i l → l.length + m + after.val.length + suffix.toList.length ≤ 64 →
    (l ≠ [] ∨ k < last) →
    (∀ x, back x = x) → (∀ x, back1 x = x) → (∀ x, back2 x = x) → (∀ x, back3 x = x) →
    ∃ res col, merkle.proof.Proof.reconstruct_root_inner_loop3 AI.FamilyInst DI HI LB IInst EInst
        (fun c => (c.1, j0)) (fun c => (a0', c.2)) a0 i0
        back back1 { slice := os.deref, i := k - first } back2 back3 back4 leaves I hasher it none l1
        r v v1 v2 v3 v4 v5 after suffix sibs a i c scr = ok (res, col) ∧
      ∀ ra, res = .Ok ra ↔ ∃ ds c', rebuildPeaksN law ae r.start.1.val r.end.1.val els sibs.val peaks
          k last c.val = some (ds, c') ∧ c' = sibs.val.length ∧
        (foldPeaksN law (l ++ ds ++ after.val ++ suffix.toList) (foldCountN v.val.length I.val)).map
          (commitF law leaves.1 I) = some ra := by
  have hosl : os.deref.val.length = last - first := by
    rw [deref_val, hos]; simp; omega
  intro m
  induction m with
  | zero =>
    intro k x it c scr a i l back back2 back1 back3 back4 hm hf hkl hv hy hh hroom hne hb hb1 hb2 hb3
    have hk : k = last := by omega
    subst hk
    have hr : readN r.start.1.val r.end.1.val x = els.length := by
      have := hend x hv
      simp only [readN]; omega
    rw [hr, List.drop_length] at hy
    cases hy with
    | done hnext =>
    rename_i it1
    obtain ⟨a1, i1, b5, b6, b7, he1, hh1, hb5, hb6⟩ := loop3_loop0_eq (AI := AI) (HI := HI) DI LB IInst
      EInst v2.deref after (by rw [deref_val]; exact hafter) _ 0 a i l (fun a => a) (fun i => i) back4
      rfl hh (by omega) (fun _ => rfl) (fun _ => rfl)
    rw [List.drop_zero] at hh1
    rw [merkle.proof.Proof.reconstruct_root_inner_loop3, iter_next_none _ _ (by omega),
      rebuildPeaksN, dite_eq_left (Or.inl (le_refl _))]
    simp only [Std.bind_ok, uncurry_apply_pair, slice_iter_eq, zip_eq, he1]
    -- The trailing accumulator, if any, is pushed last.
    rcases suffix with _ | digest
    rotate_left
    have hroom1 : l.length + after.val.length < 64 := by
      simp only [Option.toList, List.length_singleton] at hroom; omega
    obtain ⟨a2, i2, he2, hh2⟩ := push_eq (AI := AI) (HI := HI) DI LB IInst EInst a1 i1 _ digest hh1
      (by simp only [List.length_append]; omega)
    change Holds a2 i2 (l ++ after.val ++ (some digest).toList) at hh2
    simp only [he2, Std.bind_ok, uncurry_apply_pair]
    rotate_left
    have hh2 : Holds a1 i1 (l ++ after.val ++ (none : Option D).toList) := by simpa using hh1
    rename' a1 => a2, i1 => i2
    all_goals
      simp only [Std.bind_ok, uncurry_apply_pair, hnext, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
        ite_false]
      by_cases hc : c.val = sibs.val.length
      · have hc' : (c != sibs.len) = false := by
          simp only [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; rw [hc]; simp
        obtain ⟨t, ht, htp⟩ := inactive_eq (AI := AI) (bp := ⟨l1, r, v, v1, v2, v3, v4, v5⟩) I
        obtain ⟨s3, hs3, hs3p⟩ := prefix_eq a2 i2 _ hh2
          (by simp only [List.length_append]; omega)
        have hne' : s3.val ≠ [] := by
          rw [hs3p]
          rcases hne with h | h
          · simp [h]
          · omega
        simp only [hc', Bool.false_eq_true, ite_false, ht, Std.bind_ok, hb, hb1, hb2, hb3, hb5, hb6,
          hs3, hroot leaves t I s3 hne', hs3p, htp, ok_or_eq]
        refine ⟨_, _, rfl, fun ra => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · intro h
          exact ⟨[], _, ⟨rfl, rfl⟩, hc, by
            rw [List.append_nil]
            split at h
            · rename_i heq
              simp only [core.result.Result.Ok.injEq] at h
              rw [heq, h]
            · simp at h⟩
        · rintro ⟨ds, c', ⟨rfl, rfl⟩, -, h⟩
          rw [List.append_nil] at h
          rw [h]
      · have hc' : (c != sibs.len) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h; apply hc; rw [h]; simp
        simp only [hc', ite_true]
        refine ⟨_, _, rfl, fun ra => ?_⟩
        simp only [reduceCtorEq, false_iff]
        rintro ⟨ds, c', h, h', -⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact hc (h.2.trans h')
  | succ m ih =>
    intro k x it c scr a i l back back2 back1 back3 back4 hm hf hkl hv hy hh hroom hne hb hb1 hb2 hb3
    have hkp : k < peaks.length := by omega
    have hk : k < last := by omega
    rw [List.drop_eq_getElem_cons hkp] at hv
    obtain ⟨hv1, hv2, hv3, hv4⟩ := hv
    have hget : os.deref.val[k - first]'(by omega) = toSub peaks[k] := by
      simp only [deref_val, hos, List.getElem_map, List.getElem_take, List.getElem_drop]
      congr 2; omega
    obtain ⟨res1, it1, c1, scr1, e1, a1⟩ := reconstruct_digest_eq law ret ae EInst.iteratorInst LB lb r
      els hels sibs _ (toSub peaks[k]) it c scr (nodes _ (List.getElem_mem hkp)) rfl hv2 (by simp only [toSub]; omega)
      (by simp only [toSub]; rw [hv1]; exact hy)
    rw [merkle.proof.Proof.reconstruct_root_inner_loop3, iter_next_some _ _ (by omega), hget,
      rebuildPeaksN, dite_eq_right (by omega)]
    simp only [Std.bind_ok, uncurry_apply_pair, e1]
    simp only [toSub] at a1
    revert a1
    cases rebuildN law ae r.start.1.val r.end.1.val els sibs.val peaks[k].position peaks[k].height.val
        peaks[k].start.val c.val with
    | none =>
      rintro ⟨e, rfl⟩
      simp only [branch_err_eq, from_residual_err_eq, Std.bind_ok]
      exact ⟨_, _, rfl, fun ra => by simp⟩
    | some w =>
      obtain ⟨d0, k1⟩ := w
      rintro ⟨rfl, rfl, hy1⟩
      obtain ⟨a2, i2, he2, hh2⟩ := push_eq (AI := AI) (HI := HI) DI LB IInst EInst a i l d0 hh (by omega)
      simp only [branch_ok_eq, Std.bind_ok, he2, uncurry_apply_pair]
      obtain ⟨res, col, h1, h2⟩ := ih (k + 1) (x + 2 ^ peaks[k].height.val) it1 c1 scr1 a2 i2
        (l ++ [d0]) back (fun x => back2 x) back1 (fun x => back3 x) (fun _ => back4 none) (by omega)
        (by omega) (by omega) hv4 (by rw [← hv1]; exact hy1) hh2 (by simp; omega) (Or.inl (by simp)) hb
        hb1 hb2 hb3
      rw [show k + 1 - first = k - first + 1 by omega] at h1
      refine ⟨res, col, h1, fun ra => (h2 ra).trans ?_⟩
      constructor
      · rintro ⟨ds, c', h3, h4, h5⟩
        rw [h3]
        exact ⟨d0 :: ds, c', rfl, h4, by simpa using h5⟩
      · rintro ⟨ds, c', h3, h4, h5⟩
        split at h3
        · simp at h3
        · rename_i ds2 c2 h6
          simp only [Option.some.injEq, Prod.mk.injEq] at h3
          obtain ⟨rfl, rfl⟩ := h3
          exact ⟨ds2, c2, h6, h4, by simpa using h5⟩

end Overlap

/-! ## `range_root` on the layout of a range -/

section Range

variable {N D E : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N} (law : Lawful H A nodes) {AE : merkle.formal.environment.proof.LeafBytes E}
  (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))

/-- The layout of the range `[s, e)`: the peaks `[first, last)` overlap it, the proof folds the first
`folded` peaks and lists `la` peaks after the range. -/
structure Geo (peaks : List element.Peak) (s e I first last folded la : Nat) : Prop where
  lt : first < last
  le : last ≤ peaks.length
  before : ∀ j (h : j < peaks.length), j < first → EndsBefore peaks[j] s
  holds : ∀ h : first < peaks.length, ¬EndsBefore peaks[first] s
  inside : ∀ j (h : j < peaks.length), first ≤ j → j < last → peaks[j].start.val < e
  after : ∀ h : last < peaks.length, e ≤ peaks[last].start.val
  fold : folded = if backwardF law then min I first else first
  listed : la = if backwardF law then min (I - last) (peaks.length - last) else peaks.length - last

/-- The digests of a proof before its siblings. -/
def headN (len first last folded la : Nat) : Nat :=
  leadN folded + (first - folded) + la + trailN (last + la) len

/-- The peak list of a proof whose overlapping peaks are rebuilt to `ds`. -/
def listN (len first last folded la : Nat) (digests ds : List D) : List D :=
  digests.take (leadN folded + (first - folded)) ++ ds ++
    (digests.drop (leadN folded + (first - folded))).take la ++
    (digests.drop (headN len first last folded la - 1)).take (trailN (last + la) len)

/-- A range has one layout. -/
theorem Geo.unique {peaks : List element.Peak} {s e I f l fo la f' l' fo' la' : Nat}
    (g : Geo law peaks s e I f l fo la) (g' : Geo law peaks s e I f' l' fo' la') :
    f' = f ∧ l' = l ∧ fo' = fo ∧ la' = la := by
  have h1 := g.lt; have h2 := g.le; have h1' := g'.lt; have h2' := g'.le
  have hf : f' = f := by
    rcases Nat.lt_trichotomy f' f with h | h | h
    · exact absurd (g.before f' (by omega) h) (g'.holds (by omega))
    · exact h
    · exact absurd (g'.before f (by omega) h) (g.holds (by omega))
  subst hf
  have hl : l' = l := by
    rcases Nat.lt_trichotomy l' l with h | h | h
    · have := g.inside l' (by omega) (by omega) h
      have := g'.after (by omega)
      omega
    · exact h
    · have := g'.inside l (by omega) (by omega) h
      have := g.after (by omega)
      omega
  subst hl
  exact ⟨rfl, rfl, by rw [g.fold, g'.fold], by rw [g.listed, g'.listed]⟩

/-- A nonempty range inside valid peaks has a layout. -/
theorem geo_exists (peaks : alloc.vec.Vec element.Peak) (I : Std.Usize) (s e : Std.U64) (n : Nat)
    (v : ValidFrom peaks.val 0 n) (hse : s.val < e.val) (hsn : s.val < n)
    (hI : I.val ≤ peaks.val.length) :
    ∃ first last folded la, Geo law peaks.val s.val e.val I.val first last folded la := by
  have hd : (alloc.vec.Vec.deref peaks).val = peaks.val := deref_val peaks
  obtain ⟨o, -, ho, hp⟩ := spec_exists (rh_spec_and
    (rh_layout_some peaks.deref I (backwardF law) s e n (by rw [hd]; exact v) hse hsn
      (by simpa [Slice.length, hd] using hI))
    (range_layout.spec peaks.deref I (backwardF law) s e))
  obtain ⟨l, rfl⟩ := Option.ne_none_iff_exists'.mp ho
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8, h9⟩ := hp l rfl
  simp only [Slice.length, hd] at h2 h4 h5 h6 h7 h9
  exact ⟨_, _, _, _, h1, h2, h4, h5, h6, h7, h8, h9⟩

/-- What an `Ok` of `range_root` says about the peaks and the layout. -/
theorem range_root_facts (n : Std.U64) (I : Std.Usize) (s count : Std.U64) (els : Slice E)
    (digests : Slice D) (ra : D) (u : alloc.vec.Vec (Std.U64 × D))
    (h : range.range_root H AE nodes n I s count els digests false (alloc.vec.Vec.new (Std.U64 × D)) =
      ok (.Ok ra, u)) :
    ∃ peaks first last folded la ds, u = alloc.vec.Vec.new (Std.U64 × D) ∧
      peaksF law n = some peaks ∧ peaks.val.length ≤ 64 ∧ ValidFrom peaks.val 0 n.val ∧
      0 < count.val ∧ s.val + count.val ≤ n.val ∧ I.val ≤ peaks.val.length ∧
      Geo law peaks.val s.val (s.val + count.val) I.val first last folded la ∧
      headN peaks.val.length first last folded la ≤ digests.val.length ∧
      rebuildPeaksN law ae s.val (s.val + count.val) els.val
        (digests.val.drop (headN peaks.val.length first last folded la)) peaks.val first last 0 =
          some (ds, digests.val.length - headN peaks.val.length first last folded la) ∧
      (foldPeaksN law (listN peaks.val.length first last folded la digests.val ds)
        (foldCountN folded I.val)).map (commitF law n I) = some ra := by
  obtain ⟨x, hx, hu, hL⟩ := spec_exists (range_root_listed law ae n I s count els digests)
  rw [h] at hx
  simp only [ok.injEq] at hx
  subst hx
  obtain ⟨L, u', f, hl, hf, rfl⟩ := hL ra rfl
  have sp := range_list.spec law ae n I s count els digests (alloc.vec.Vec.new (Std.U64 × D))
  rw [hl, Std.WP.spec_ok] at sp
  obtain ⟨peaks, last, ds, hpk, h64, hv, hc0, hsn, -, hi, hfl, hll, h4, h5, h6, h7, hfo, hta, htf,
    hhe, hhd, hrb, hli⟩ := sp.2 L rfl
  simp only [vec_length, Slice.length] at *
  have hτ : L.tail.val = last + (L.tail.val - last) := by rw [hta]; split <;> omega
  have hh : L.head.val = headN peaks.val.length L.first.val last L.folded.val (L.tail.val - last) := by
    rw [headN, ← hτ, hhe]
  refine ⟨peaks, L.first.val, last, L.folded.val, L.tail.val - last, ds, hu, hpk, h64, hv, hc0, hsn, hi,
    ⟨hfl, hll, h4, h5, h6, h7, hfo, ?_⟩, by rw [← hh]; exact hhd, by rw [← hh]; exact hrb, ?_⟩
  · rw [hta]; split <;> omega
  · rw [listN, ← hh, ← hτ, ← hli, ← htf, hf]; rfl

set_option maxHeartbeats 4000000 in
include law ae in
/-- `range_list` lists a proof whose digests are those its layout reads. -/
theorem range_list_ok (n : Std.U64) (I : Std.Usize) (s count : Std.U64) (els : Slice E)
    (digests : Slice D) (peaks : alloc.vec.Vec element.Peak)
    (hpk : peaksF law n = some peaks) (small : peaks.length ≤ 64)
    (valid : ValidFrom peaks.val 0 n.val) (pos : 0 < count.val)
    (inside : s.val + count.val ≤ n.val) (hI : I.val ≤ peaks.length)
    (hels : els.length = count.val)
    (hcore : ∀ first last folded la, Geo law peaks.val s.val (s.val + count.val) I.val first last
      folded la → headN peaks.val.length first last folded la ≤ digests.val.length ∧
      ∃ ds, rebuildPeaksN law ae s.val (s.val + count.val) els.val
        (digests.val.drop (headN peaks.val.length first last folded la)) peaks.val first last 0 =
          some (ds, digests.val.length - headN peaks.val.length first last folded la)) :
    range.range_list H AE nodes n I s count els digests false (alloc.vec.Vec.new (Std.U64 × D))
      ⦃ r => ∃ L, r.1 = .Ok L ⦄ := by
  have hpeaks : H.peaks nodes n = ok (some peaks) := by
    obtain ⟨x, hx, hxp⟩ := spec_exists (commonware_storage.merkle.formal.peaks.spec law n)
    rw [hx, hxp, hpk]
  have hnmax : n.val ≤ U64.max := by scalar_tac
  have hsmall : peaks.val.length ≤ 64 := small
  have hgeo : ∀ j (h : j < peaks.val.length), peaks.val[j].height.val < 64 ∧
      peaks.val[j].start.val + 2 ^ peaks.val[j].height.val ≤ U64.max := fun j h => by
    have := validFrom_get peaks.val 0 n.val valid j h
    omega
  have hvalid : ValidFrom (alloc.vec.Vec.deref peaks).val 0 n.val := by
    simpa [deref_val] using valid
  have hlay := fun (b : Bool) (e : Std.U64) (he : e.val = s.val + count.val) =>
    rh_spec_and (rh_layout_some (alloc.vec.Vec.deref peaks) I b s e n.val hvalid (by omega)
      (by omega) (by simpa [Slice.length, deref_val] using hI))
      (range_layout.spec (alloc.vec.Vec.deref peaks) I b s e)
  have htot := fun (first last : Std.Usize) (e : Std.U64) (hfl : first.val ≤ last.val)
    (hl : last.val ≤ (alloc.vec.Vec.deref peaks).length) hlen =>
    rh_total law (alloc.vec.Vec.deref peaks) last s e hl (by simpa [deref_val] using hgeo)
      (last.val - first.val) first rfl hfl hlen
  unfold range.range_list
  simp only [hpeaks, core.option.Option.ok_or_some, branch_ok_eq, Std.bind_ok, bind_tc_ok]
  step*
  case h2 => exact absurd (b_post.mpr (by simpa using hvalid)) ‹¬b = true›
  obtain ⟨layout, hlay⟩ := Option.ne_none_iff_exists'.mp o1_post
  have hr1 := (r1_post layout).mpr hlay
  subst hr1
  rw [‹cf1 = core.ops.control_flow.ControlFlow.Continue val1›] at cf1_post
  simp only [core.ops.control_flow.ControlFlow.Continue.injEq] at cf1_post
  have e := cf1_post.symm
  subst e
  step*
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9⟩ := o1_post1 layout hlay
  simp only [Slice.length, deref_val, b1_post] at hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9
  simp only [end_post] at hl6 hl7
  have hla : layout.listed_after.val ≤ peaks.val.length - layout.last.val := by
    rw [hl9]; split <;> omega
  have hfo : layout.folded.val ≤ layout.first.val := by rw [hl8]; split <;> omega
  have hdlen : (alloc.vec.Vec.deref peaks).length = peaks.val.length := by
    simp [Slice.length, deref_val]
  have hU : 65536 ≤ Usize.max := by scalar_tac
  obtain ⟨hple, ds0, hrb⟩ := hcore layout.first.val layout.last.val layout.folded.val
    layout.listed_after.val ⟨hl1, hl2, hl4, hl5, hl6, hl7, hl8, hl9⟩
  obtain ⟨Pl, hPlen⟩ : ∃ Pl, Pl = headN peaks.val.length layout.first.val layout.last.val
    layout.folded.val layout.listed_after.val := ⟨_, rfl⟩
  rw [← hPlen] at hple hrb
  simp only [headN] at hPlen
  have hcur := rebuildPeaksN_cursor law ae s.val (s.val + count.val) els.val _ peaks.val
    layout.last.val hl2 _ _ _ _ _ rfl hrb
  have hds0 := rebuildPeaksN_length law ae _ _ _ _ _ _ _ _ _ _ _ rfl hrb
  simp only [peakSibs, Nat.zero_add] at hcur
  have hdmax : digests.val.length ≤ Usize.max := digests.property
  clear hlay o1_post1 hpeaks hcore
  split <;> step*
  all_goals try (split <;> step*)
  all_goals try (split <;> step*)
  all_goals try (exfalso; exact o1_post (ok_or_break_none o1 r1 cf1 _ cf1_post r1_post ‹_›))
  all_goals try (have ho2 := ok_or_break_none o2 r2 cf2 _ cf2_post r2_post ‹_›; rw [o2_post] at ho2; cases ho2)
  all_goals try (rename' val2 => siblings)
  all_goals try (rename' val3 => result)
  all_goals try (have key := try_cont r3 cf3 _ cf3_post ‹_›; subst key)
  all_goals try (have key := try_break r3 cf3 _ cf3_post ‹_›; obtain ⟨error, hr⟩ := key; subst hr)
  all_goals
    have hendv : «end».val = s.val + count.val := end_post
  -- The side conditions about the layout and the sibling count.
  all_goals try first
    | (simpa [Slice.length, deref_val] using hl2)
    | (simp only [hendv, deref_val]; omega)
  all_goals try
    (have hsv : siblings = v := by
       have h1 := (r2_post _).mp (try_cont r2 cf2 _ cf2_post ‹_›)
       rw [o2_post] at h1
       exact (Option.some.inj h1).symm
     have hsib : siblings.val = (((peaks.val.drop layout.first.val).take
         (layout.last.val - layout.first.val)).flatMap (fun pk =>
           sibsN law s.val (s.val + count.val) pk.position pk.height.val pk.start.val)).length := by
       rw [hsv, o2_post1, hendv, deref_val])
  all_goals try
    (have hhead : head.val = Pl := by
       clear hrb htot hgeo
       rw [hPlen]
       simp only [leadN, trailN]
       split_ifs <;> scalar_tac)
  all_goals try
    (have hdl' : digests.val.length = head.val + siblings.val := by
       rw [hhead, hsib]; omega)
  all_goals try
    (have hs3 : s3.val = digests.val.drop Pl := by rw [s3_post, hhead])
  all_goals try simp only at r3_post
  all_goals try (obtain ⟨ds, hds, hlist1⟩ := r3_post)
  all_goals try rw [hs3, hendv, deref_val] at hds
  all_goals try (have hds2 := hds.symm.trans hrb)
  all_goals try simp only [Option.some.injEq, Prod.mk.injEq] at hds2
  all_goals try (obtain ⟨hds1, hres⟩ := hds2)
  all_goals try
    (have hdsl : ds.length ≤ 64 := by
       rw [hds1]; omega)
  all_goals try
    (try simp only at r3_post
     rw [hs3, hendv, deref_val] at r3_post
     have h2 := r3_post.symm.trans hrb
     cases h2)
  all_goals try (have hcast : i11.val = count.val := by rw [i11_post, cast_len_u64]; exact hels)
  all_goals try (have hlist := congrArg List.length collected1_post1; simp at hlist)
  all_goals try (have hlist1' := congrArg List.length hlist1; simp at hlist1')
  all_goals try (have hlist2 := congrArg List.length collected3_post1; simp at hlist2)
  all_goals try simp only [vec_length]
  all_goals try clear htot hgeo hrb hl4 hl5 hl6 hl7 valid hvalid
  all_goals try (have hdlv : digests.len.val = digests.val.length := Slice.len_val digests)
  all_goals try (have hpl := len_val peaks)
  all_goals try (have hpv := vec_length peaks)
  all_goals try simp only [Slice.length] at s3_post1
  all_goals first
    | (exfalso; have h := ‹digests.len < head›; rw [UScalar.lt_equiv] at h; omega)
    | (exfalso; have h := ‹i7 < siblings›; rw [UScalar.lt_equiv, i7_post] at h; omega)
    | (exfalso
       have h := ‹i9 > siblings›
       rw [gt_iff_lt, UScalar.lt_equiv, i9_post] at h
       omega)
    | (exfalso
       have h := ‹(result != s3.len) = true›
       simp only [bne_iff_ne, ne_eq] at h
       apply h
       apply UScalar.eq_of_val_eq
       rw [hres, Slice.len_val]
       simp only [Slice.length]
       omega)
    | (have h0 : (0#usize).val = 0 := by simp
       rw [h0]; omega)
    | omega
    | (simp only [vec_length, Slice.length, deref_val] at *; omega)
    | scalar_tac


include law ae in
/-- `range_root` returns the root of a proof whose digests are those its layout reads and whose peak
list folds. -/
theorem range_root_ok (n : Std.U64) (I : Std.Usize) (s count : Std.U64) (els : Slice E)
    (digests : Slice D) (peaks : alloc.vec.Vec element.Peak)
    (hpk : peaksF law n = some peaks) (small : peaks.val.length ≤ 64)
    (valid : ValidFrom peaks.val 0 n.val) (pos : 0 < count.val)
    (inside : s.val + count.val ≤ n.val) (hI : I.val ≤ peaks.val.length)
    (hels : els.length = count.val) (first last folded la : Nat)
    (geo : Geo law peaks.val s.val (s.val + count.val) I.val first last folded la) (ds : List D)
    (hle : headN peaks.val.length first last folded la ≤ digests.val.length)
    (hrb : rebuildPeaksN law ae s.val (s.val + count.val) els.val
      (digests.val.drop (headN peaks.val.length first last folded la)) peaks.val first last 0 =
        some (ds, digests.val.length - headN peaks.val.length first last folded la)) (ra : D)
    (hf : (foldPeaksN law (listN peaks.val.length first last folded la digests.val ds)
      (foldCountN folded I.val)).map (commitF law n I) = some ra) :
    range.range_root H AE nodes n I s count els digests false (alloc.vec.Vec.new (Std.U64 × D)) =
      ok (.Ok ra, alloc.vec.Vec.new (Std.U64 × D)) := by
  obtain ⟨⟨r, u⟩, hx, ⟨L, hL⟩, hu, hli⟩ := spec_exists (rh_spec_and
    (range_list_ok law ae n I s count els digests peaks hpk small valid pos inside hI hels
      (fun f l fo a g => by
        obtain ⟨rfl, rfl, rfl, rfl⟩ := geo.unique law g
        exact ⟨hle, ds, hrb⟩))
    (range_list.spec law ae n I s count els digests (alloc.vec.Vec.new (Std.U64 × D))))
  simp only at hL hu
  subst hL hu
  obtain ⟨f, hff, hfc⟩ := Option.map_eq_some_iff.mp hf
  -- The fold of the list `range_list` returns is that of the layout.
  obtain ⟨peaks', last', ds', hpk', -, -, -, -, -, -, hfl, hll, h4, h5, h6, h7, hfo, hta, htf,
    hhe, hhd, hrb', hli'⟩ := hli L rfl
  obtain rfl : peaks' = peaks := by rw [hpk] at hpk'; exact (Option.some.inj hpk').symm
  simp only [vec_length, Slice.length] at *
  have hτ : L.tail.val = last' + (L.tail.val - last') := by rw [hta]; split <;> omega
  obtain ⟨e1, e2, e3, e4⟩ := geo.unique law (f' := L.first.val) (l' := last') (fo' := L.folded.val)
    (la' := L.tail.val - last') ⟨hfl, hll, h4, h5, h6, h7, hfo, by rw [hta]; split <;> omega⟩
  subst e2
  have hh : L.head.val = headN peaks'.val.length first last' folded la := by
    rw [headN, ← e4, ← hτ, ← e1, ← e3, hhe]
  rw [hh, e1, hrb] at hrb'
  simp only [Option.some.injEq, Prod.mk.injEq, and_true] at hrb'
  subst hrb'
  have hlist : foldPeaksN law L.list.val L.to_fold.val = some f := by
    rw [htf, hli', e1, e3, hh, e4, show L.tail.val = last' + la by omega]
    exact hff
  obtain ⟨o, ho, hop⟩ := spec_exists (fold_peaks.spec law L.to_fold L.list.deref)
  rw [deref_val, hlist] at hop
  subst hop
  obtain ⟨c, hc, hcp⟩ := spec_exists (commit.spec law n I f)
  unfold range.range_root
  simp only [hx, Std.bind_ok, uncurry_apply_pair, branch_ok_eq, bind_tc_ok, ho,
    core.option.Option.ok_or_some, hc, hcp, hfc]

end Range

/-! ## Production's reconstruction -/

section Main

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.proof.Proof.reconstruct_root_inner.closure_1

variable {F H E T4 PT NT PHT II : Type _} {D : Type} {AI : assumed.AF F PT NT PHT}
  {HI : merkle.hasher.Hasher H F D PT NT PHT}

/-- A location that `Position::try_from` converts is at most the family's `MAX_LEAVES`. -/
theorem try_from_le (l : merkle.location.Location F) (size : merkle.position.Position F)
    (m : merkle.location.Location F) (hm : AI.FamilyInst.MAX_LEAVES = ok m)
    (h : merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from AI.FamilyInst l =
      ok (.Ok size)) : l.1.val ≤ m.1.val := by
  unfold merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from
    merkle.location.Location.is_valid at h
  obtain ⟨i, u⟩ := l
  simp only [hm, location_as_u64_eq, Std.bind_ok] at h
  by_contra hc
  have : ¬ i.val ≤ m.1.val := by simpa using hc
  simp [this] at h

/-- `Blueprint::from_plan` rejects more inactive peaks than there are peaks. -/
theorem from_plan_err (plan : merkle.proof.RangePlan F) (I : Std.Usize) (bagging : merkle.Bagging)
    (hI : plan.before.length + plan.overlapping.length + plan.after.length < I.val) :
    merkle.proof.Blueprint.from_plan AI.FamilyInst plan I bagging ⦃ r => ∃ e, r = .Err e ⦄ := by
  unfold merkle.proof.Blueprint.from_plan
  simp only [alloc.vec.Vec.length] at hI
  have hmax := I.hBounds
  step*

theorem take_one_zero {α : Type _} (l : List α) (h : 0 < l.length) : [l[0]] = l.take 1 := by
  cases l with
  | nil => simp at h
  | cons a l => rfl

theorem take_one_drop {α : Type _} (l : List α) (i j : Nat) (e : i = j) (h : j < l.length) :
    [l[j]] = (l.drop i).take 1 := by
  subst e
  rw [List.drop_eq_getElem_cons h]; rfl

theorem slice_drop_take {α : Type _} (l : List α) (a a' b c : Nat) (h1 : a' = a) (h2 : b = a + c) :
    l.slice a' b = (l.drop a).take c := by
  subst h1 h2
  simp [List.slice]

/-- `Blueprint::split_proof_digests` cuts a proof with exactly the digests the blueprint reads, and
rejects every other proof. -/
theorem split_eq (bp : merkle.proof.Blueprint F) (digests : Slice D)
    (small : bp.prefix_active_peaks.val.length + bp.after_peaks.val.length ≤ 64)
    (sibs : bp.siblings.val.length ≤ 8192) :
    merkle.proof.Blueprint.split_proof_digests AI.FamilyInst bp digests ⦃ r =>
      (digests.val.length = leadN bp.fold_prefix.val.length + bp.prefix_active_peaks.val.length +
          bp.after_peaks.val.length + leadN bp.suffix_peaks.val.length + bp.siblings.val.length →
        ∃ p, r = .Ok p ∧
          p.fold_prefix.toList = digests.val.take (leadN bp.fold_prefix.val.length) ∧
          p.prefix_active_peaks.val = (digests.val.drop (leadN bp.fold_prefix.val.length)).take
            bp.prefix_active_peaks.val.length ∧
          p.after_peaks.val = (digests.val.drop (leadN bp.fold_prefix.val.length +
            bp.prefix_active_peaks.val.length)).take bp.after_peaks.val.length ∧
          p.suffix_acc.toList = (digests.val.drop (leadN bp.fold_prefix.val.length +
            bp.prefix_active_peaks.val.length + bp.after_peaks.val.length)).take
              (leadN bp.suffix_peaks.val.length) ∧
          p.siblings.val = digests.val.drop (leadN bp.fold_prefix.val.length +
            bp.prefix_active_peaks.val.length + bp.after_peaks.val.length +
              leadN bp.suffix_peaks.val.length)) ∧
      (digests.val.length ≠ leadN bp.fold_prefix.val.length + bp.prefix_active_peaks.val.length +
          bp.after_peaks.val.length + leadN bp.suffix_peaks.val.length + bp.siblings.val.length →
        ∃ e, r = .Err e) ⦄ := by
  have h1 : bp.prefix_active_peaks.len.val = bp.prefix_active_peaks.val.length := by simp
  have h2 : bp.after_peaks.len.val = bp.after_peaks.val.length := by simp
  have h3 : bp.siblings.len.val = bp.siblings.val.length := by simp
  have h4 : digests.len.val = digests.val.length := by simp
  unfold merkle.proof.Blueprint.split_proof_digests
  obtain ⟨b, hb, hbp⟩ := spec_exists (alloc.vec.Vec.is_empty.spec bp.fold_prefix)
  obtain ⟨b1, hb1, hbp1⟩ := spec_exists (alloc.vec.Vec.is_empty.spec bp.suffix_peaks)
  simp only [alloc.vec.Vec.length] at hbp hbp1
  have hU : 65536 ≤ Std.Usize.max := by scalar_tac
  have l0 : ∀ {α : Type _} (v : List α), (true = true) = (v.length = 0) → leadN v.length = 0 :=
    fun v h => by
      have : v.length = 0 := h.mp rfl
      simp [leadN, this]
  have l1 : ∀ {α : Type _} (v : List α), (false = true) = (v.length = 0) → leadN v.length = 1 :=
    fun v h => by
      have : v.length ≠ 0 := fun h' => by rw [h'] at h; simp at h
      simp only [leadN]; rw [ite_eq_left (by omega)]
  simp only [hb, hb1, Std.bind_ok]
  clear hb hb1
  rcases b <;> rcases b1 <;>
    simp only [lift, Std.bind_ok, core.convert.num.FromUsizeBool.from, not_true_eq_false,
      not_false_eq_true, Bool.false_eq_true, decide_true, decide_false, ite_true, ite_false,
      merkle.proof.Blueprint.split_proof_digests.closure.Insts.CoreOpsFunctionFnOnceTupleShared0D.call_once,
      merkle.proof.Blueprint.split_proof_digests.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0D.call_once]
  all_goals
    first | rw [l0 _ hbp] | rw [l1 _ hbp]
  all_goals
    first | rw [l0 _ hbp1] | rw [l1 _ hbp1]
  all_goals clear l0 l1 hbp hbp1
  all_goals step*
  all_goals try
    (refine ⟨fun h => ?_, fun _ => ⟨_, rfl⟩⟩
     exfalso
     scalar_tac)
  all_goals
    have hD : digests.val.length = suffix_end.val + bp.siblings.val.length := by scalar_tac
    clear s_post1 s1_post1 s2_post1
    refine ⟨fun _ => ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd (by scalar_tac) h⟩
    · first
        | (simp only [Option.toList, List.take_zero]; done)
        | (subst_vars; exact take_one_zero _ _)
    · rw [s_post]; exact slice_drop_take _ _ _ _ _ (by first | rfl | simp) (by scalar_tac)
    · rw [s1_post]; exact slice_drop_take _ _ _ _ _ (by scalar_tac) (by scalar_tac)
    · first
        | (simp only [Option.toList, List.take_zero]; done)
        | (rw [x_post]; exact take_one_drop _ _ _ (by scalar_tac) _)
    · rw [s2_post]; congr 1; scalar_tac

variable {A : core.convert.AsRef D (Slice Std.U8)} {hasher : H}
  (law : Lawful (NI AI HI) A ({ hasher, family := () } : merkle.formal.environment.proof.FamilyNodes F H))
  (ret : Returns AI HI) (LB : merkle.proof.LeafBytes E)
  (IInst : core.iter.traits.collect.IntoIterator T4 E II)
  (EInst : core.iter.traits.exact_size.ExactSizeIterator II E)
  {AE : merkle.formal.environment.proof.LeafBytes E}
  (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))
  (lb : ∀ v scr, ∃ scr', LB.as_bytes v scr = ok (elemF ae v, scr'))
  (hroot : ∀ (leaves : merkle.location.Location F) (toFold committed : Std.Usize) (peaks : Slice D),
    peaks.val ≠ [] →
    HI.root_with_folded_peaks (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter D)
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT D) hasher
      leaves toFold committed peaks =
        ok ((foldPeaksN law peaks.val toFold.val).map (commitF law leaves.1 committed)))

/-- A suffix of valid peaks is valid from the start of its first peak, or from the end. -/
theorem validFrom_drop : ∀ (ps : List element.Peak) (x n k : Nat), ValidFrom ps x n →
    ∃ y, ValidFrom (ps.drop k) y n := by
  intro ps
  induction ps with
  | nil => intro x n k h; exact ⟨x, by simpa using h⟩
  | cons p ps ih =>
    intro x n k h
    cases k with
    | zero => exact ⟨x, h⟩
    | succ k => exact ih _ n k h.2.2.2

/-- The bagging that the hasher returns is that of `FamilyNodes`. -/
theorem backward_eq (b : merkle.Bagging) (hb : HI.root_bagging hasher = ok b) :
    backwardF law = backwardOf b := by
  obtain ⟨x, hx, hxp⟩ := spec_exists (backward.spec law)
  simp only [merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes,
    merkle.formal.environment.proof.FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.backward,
    hb, Std.bind_ok, merkle.Bagging.Insts.CoreCmpPartialEqBagging.eq] at hx
  rw [← hxp]
  cases b <;> simp_all [backwardOf, merkle.Bagging.read_discriminant]

include ret in
/-- The blueprint of a valid nonempty range follows its layout. -/
theorem blueprint_eq (v s e : Std.U64) (I : Std.Usize) (l : alloc.vec.Vec element.Peak)
    (b : merkle.Bagging) (hb : HI.root_bagging hasher = ok b)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI
      { hasher, family := () } v = ok (some l))
    (valid : ValidFrom l.val 0 v.val) (small : l.val.length ≤ 64)
    (hse : s.val < e.val) (hev : e.val ≤ v.val) :
    ∃ r, merkle.proof.Blueprint.new AI.FamilyInst (v, ()) I b { start := (s, ()), «end» := (e, ()) } = ok r ∧
      (l.val.length < I.val → ∃ er, r = .Err er) ∧
      (∀ first last folded la, I.val ≤ l.val.length →
        Geo law l.val s.val e.val I.val first last folded la →
        ∃ bp, r = .Ok bp ∧ bp.range = { start := (s, ()), «end» := (e, ()) } ∧
          bp.range_peaks.val = ((l.val.drop first).take (last - first)).map toSub ∧
          bp.fold_prefix.val.length = folded ∧
          bp.prefix_active_peaks.val.length = first - folded ∧
          bp.after_peaks.val.length = la ∧
          bp.suffix_peaks.val.length = l.val.length - last - la ∧
          bp.siblings.val.length =
            (peakSibs law s.val e.val ((l.val.drop first).take (last - first))).length) := by
  obtain ⟨r0, hr0, plan, rfl, h1, h2, h3, h4, h5, h6⟩ := spec_exists
    (range_plan_new.spec ret law v s e l hp valid small hse hev)
  have hfl := filters_length s.val e.val l.val
  have hsum : plan.before.length + plan.overlapping.length + plan.after.length = l.val.length := by
    simp only [alloc.vec.Vec.length, h3, h4, h5, List.length_map]; exact hfl
  unfold merkle.proof.Blueprint.new
  simp only [hr0, Std.bind_ok, branch_ok_eq]
  by_cases hI : I.val ≤ l.val.length
  · obtain ⟨r1, hr1, bp, rfl, g1, g2, g3, g4, g5, g6, g7⟩ := spec_exists
      (from_plan.spec (AI := AI) plan I b (by omega) (by omega))
    refine ⟨_, hr1, fun h => absurd h (by omega), fun first last folded la _ g => ⟨bp, rfl, ?_⟩⟩
    obtain ⟨c1, c2, c3⟩ := rh_classify l.val v.val s.val e.val valid first last g.lt.le g.le g.before
      g.holds g.inside g.after
    have hlt := g.lt; have hle := g.le; have hfo := g.fold; have hla := g.listed
    rw [backward_eq law b hb] at hfo hla
    have b1 : plan.before.val.length = first := by rw [h3, c1]; simp; omega
    have b2 : plan.overlapping.val.length = last - first := by rw [h4, c2]; simp; omega
    have b3 : plan.after.val.length = l.val.length - last := by rw [h5, c3]; simp
    simp only [alloc.vec.Vec.length, b1, b2, b3, show first + (last - first) = last by omega]
      at g4 g5 g6 g7
    rw [← hfo] at g4 g5
    rw [← hla] at g6 g7
    have hf1 : folded ≤ first := by rw [hfo]; split <;> omega
    have hf2 : la ≤ l.val.length - last := by rw [hla]; split <;> omega
    refine ⟨by rw [g1, h2], by rw [g3, h4, c2], ?_, ?_, ?_, ?_, ?_⟩
    · rw [g4, List.length_take, b1]; omega
    · rw [g5, List.length_drop, b1]
    · rw [g6, List.length_take, b3]; omega
    · rw [g7, List.length_drop, b3]
    · rw [g2, h6, List.length_map, c2]; rfl
  · obtain ⟨r1, hr1, er, rfl⟩ := spec_exists (from_plan_err (AI := AI) plan I b (by omega))
    exact ⟨_, hr1, fun _ => ⟨er, rfl⟩, fun _ _ _ _ h => absurd h hI⟩

omit law ret in
/-- A blueprint of more leaves than the family allows is an error. -/
theorem blueprint_err (v s e : Std.U64) (I : Std.Usize) (b : merkle.Bagging)
    (m : merkle.location.Location F) (hm : AI.FamilyInst.MAX_LEAVES = ok m) (hv : m.1.val < v.val)
    (hse : s.val < e.val) (hev : e.val ≤ v.val) :
    ∃ er, merkle.proof.Blueprint.new AI.FamilyInst (v, ()) I b { start := (s, ()), «end» := (e, ()) } =
      ok (.Err er) := by
  obtain ⟨mv, _⟩ := m
  simp only at hv
  have h1 : ¬ v ≤ mv := by scalar_tac
  unfold merkle.proof.Blueprint.new merkle.proof.RangePlan.new
    merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from
    merkle.location.Location.is_valid
  rw [location_range_is_empty_eq]
  simp only [Std.bind_ok, show ¬(e.val ≤ s.val) by omega, decide_false, Bool.false_eq_true,
    ite_false]
  rw [location_gt_eq]
  simp only [Std.bind_ok, show ¬(v.val < e.val) by omega, decide_false, Bool.false_eq_true,
    ite_false, hm, location_as_u64_eq, h1, branch_err_eq, from_residual_err_eq, uncurry_apply_pair]
  exact ⟨_, rfl⟩

omit law ret in
/-- `Location::is_valid_index` compares with `MAX_LEAVES`. -/
theorem is_valid_index_eq (l m : merkle.location.Location F) (hm : AI.FamilyInst.MAX_LEAVES = ok m) :
    merkle.location.Location.is_valid_index AI.FamilyInst l = ok (decide (l.1.val < m.1.val)) := by
  obtain ⟨l, _⟩ := l; obtain ⟨m, _⟩ := m
  unfold merkle.location.Location.is_valid_index
  simp only [hm, location_as_u64_eq, Std.bind_ok]
  rfl

omit law ret in
/-- `Location::checked_add` adds up to `MAX_LEAVES`. -/
theorem checked_add_eq (l m : merkle.location.Location F) (hm : AI.FamilyInst.MAX_LEAVES = ok m) (x : Std.U64) :
    ∃ o, merkle.location.Location.checked_add AI.FamilyInst l x = ok o ∧
      (l.1.val + x.val ≤ m.1.val → ∃ v : Std.U64, o = some (v, ()) ∧ v.val = l.1.val + x.val) ∧
      (¬l.1.val + x.val ≤ m.1.val → o = none) := by
  obtain ⟨l, _⟩ := l; obtain ⟨m, _⟩ := m
  unfold merkle.location.Location.checked_add
  have hc := U64.checked_add_bv_spec l x
  simp only [lift, Std.bind_ok, hm, location_as_u64_eq, location_new_eq, uncurry_apply_pair]
  cases hco : U64.checked_add l x with
  | none =>
    rw [hco] at hc
    simp only at hc
    exact ⟨_, rfl, fun h => by scalar_tac, fun _ => rfl⟩
  | some v =>
    rw [hco] at hc
    obtain ⟨-, hv, -⟩ := hc
    by_cases h : v ≤ m
    · simp only [h, ite_true]
      exact ⟨_, rfl, fun _ => ⟨v, rfl, hv⟩, fun h' => by scalar_tac⟩
    · simp only [h, ite_false]
      exact ⟨_, rfl, fun h' => by scalar_tac, fun _ => rfl⟩

/-- The peaks of `FamilyNodes`, as `peaksF`. -/
theorem peaksF_iff (n : Std.U64) (l : alloc.vec.Vec element.Peak) :
    FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI
      { hasher, family := () } n = ok (some l) ↔ peaksF law n = some l := by
  obtain ⟨x, hx, hxp⟩ := spec_exists (peaks.spec law n)
  change FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI
      { hasher, family := () } n = ok x at hx
  rw [hx, ← hxp]
  simp

/-- The family lists valid peaks at every leaf count up to `MAX_LEAVES`: `FamilyNodes::peaks` returns
peaks that cover the leaves in order. Without it production's `RangePlan::new` may panic, diverge or
accept a proof that `range_root` rejects. -/
def PeaksValid (AI : assumed.AF F PT NT PHT) (HI : merkle.hasher.Hasher H F D PT NT PHT)
    (hasher : H) (n : Std.U64) : Prop :=
  ∀ m, AI.FamilyInst.MAX_LEAVES = ok m → n.val ≤ m.1.val →
    ∃ l, FamilyNodes.Insts.Commonware_storageMerkleFormalEnvironmentProofElementNodes.peaks AI HI
      { hasher, family := () } n = ok (some l) ∧ ValidFrom l.val 0 n.val

set_option maxHeartbeats 4000000 in
include ret lb hroot in
/-- On a nonempty iterator and valid peaks, production's `reconstruct_root_inner`, without collection,
returns, and it returns a root exactly when `range_root` returns it. -/
theorem reconstruct_root_inner_eq_range_root (proof : merkle.proof.Proof F D)
    (start : merkle.location.Location F) (elements : T4) (it : II) (els : Slice E)
    (hit : IInst.into_iter elements = ok it) (hlen : EInst.len it = ok els.len)
    (hne : els.length ≠ 0) (hy : Yields EInst.iteratorInst it els.val)
    (hpeaks : PeaksValid AI HI hasher proof.leaves.1) :
    ∃ res col, merkle.proof.Proof.reconstruct_root_inner AI.FamilyInst HI.commonware_cryptographyDigestInst HI
        LB IInst EInst proof hasher start elements none = ok (res, col) ∧
      ∀ ra, res = .Ok ra ↔ range.range_root (NI AI HI) AE { hasher, family := () } proof.leaves.1
        proof.inactive_peaks start.1 (UScalar.cast .U64 els.len) els proof.digests.deref false
        (alloc.vec.Vec.new (Std.U64 × D)) = ok (.Ok ra, alloc.vec.Vec.new (Std.U64 × D)) := by
  obtain ⟨⟨n, ⟨⟩⟩, I, dv⟩ := proof
  obtain ⟨s, ⟨⟩⟩ := start
  obtain ⟨m, hm⟩ := ret.family.max_leaves
  obtain ⟨b, hb⟩ := ret.root_bagging hasher
  obtain ⟨em, hem⟩ := ret.empty
  have hcnt : (UScalar.cast .U64 els.len).val = els.val.length := cast_len_u64 els
  simp only [Slice.length] at hne
  have hne' : ¬els.len = 0#usize := fun h => hne (by
    have := congrArg UScalar.val h; simpa using this)
  simp only at hpeaks ⊢
  -- What a root of `range_root` implies.
  have facts : ∀ ra, range.range_root (NI AI HI) AE { hasher, family := () } n I s
      (UScalar.cast .U64 els.len) els dv.deref false (alloc.vec.Vec.new (Std.U64 × D)) =
        ok (.Ok ra, alloc.vec.Vec.new (Std.U64 × D)) →
      s.val + els.val.length ≤ n.val ∧ n.val ≤ m.1.val ∧
      ∃ peaks first last folded la ds, peaksF law n = some peaks ∧ I.val ≤ peaks.val.length ∧
        Geo law peaks.val s.val (s.val + els.val.length) I.val first last folded la ∧
        headN peaks.val.length first last folded la ≤ dv.val.length ∧
        rebuildPeaksN law ae s.val (s.val + els.val.length) els.val
          (dv.val.drop (headN peaks.val.length first last folded la)) peaks.val first last 0 =
            some (ds, dv.val.length - headN peaks.val.length first last folded la) ∧
        (foldPeaksN law (listN peaks.val.length first last folded la dv.val ds)
          (foldCountN folded I.val)).map (commitF law n I) = some ra := by
    intro ra h
    obtain ⟨peaks, first, last, folded, la, ds, -, h1, -, -, -, h2, h3, h4, h5, h6, h7⟩ :=
      range_root_facts law ae _ _ _ _ _ _ _ _ h
    rw [hcnt] at h2 h4 h6
    rw [deref_val] at h5 h6 h7
    obtain ⟨size, _, htf, -⟩ := peaks_some_run ret n peaks ((peaksF_iff law n peaks).mpr h1)
    exact ⟨h2, try_from_le (n, ()) size m hm htf, peaks, first, last, folded, la, ds, h1, h3, h4, h5, h6,
      h7⟩
  -- An error agrees when `range_root` has no root.
  have bad : ∀ (er : merkle.proof.ReconstructionError)
      (col : Option (alloc.vec.Vec ((merkle.position.Position F) × D))),
      (∀ ra, ¬range.range_root (NI AI HI) AE { hasher, family := () } n I s
        (UScalar.cast .U64 els.len) els dv.deref false (alloc.vec.Vec.new (Std.U64 × D)) =
          ok (.Ok ra, alloc.vec.Vec.new (Std.U64 × D))) →
      ∃ res col', (ok (.Err er, col) : Result (core.result.Result D merkle.proof.ReconstructionError ×
          Option (alloc.vec.Vec ((merkle.position.Position F) × D)))) = ok (res, col') ∧
        ∀ ra, res = .Ok ra ↔ range.range_root (NI AI HI) AE { hasher, family := () } n I s
          (UScalar.cast .U64 els.len) els dv.deref false (alloc.vec.Vec.new (Std.U64 × D)) =
            ok (.Ok ra, alloc.vec.Vec.new (Std.U64 × D)) := by
    intro er col h
    exact ⟨_, _, rfl, fun ra => ⟨fun h' => by simp at h', fun h' => absurd h' (h ra)⟩⟩
  unfold merkle.proof.Proof.reconstruct_root_inner
  simp only [hit, hlen, hb, Std.bind_ok, hne', ite_false, is_valid_index_eq _ m hm, lift]
  by_cases hsm : s.val < m.1.val
  swap
  · simp only [hsm, decide_false, Bool.false_eq_true, ite_false]
    refine bad _ _ fun ra h => ?_
    obtain ⟨h1, h2, -⟩ := facts ra h
    omega
  simp only [hsm, decide_true, ite_true]
  obtain ⟨o, ho, ho1, ho2⟩ := checked_add_eq (s, ()) m hm (UScalar.cast .U64 els.len)
  simp only [hcnt] at ho1 ho2
  change s.val + els.val.length ≤ m.1.val → ∃ v : Std.U64, o = some (v, ()) ∧
    v.val = s.val + els.val.length at ho1
  by_cases hem' : s.val + els.val.length ≤ m.1.val
  swap
  · obtain rfl := ho2 hem'
    simp only [ho, Std.bind_ok, ok_or_eq, branch_err_eq, from_residual_err_eq]
    refine bad _ _ fun ra h => ?_
    obtain ⟨h1, h2, -⟩ := facts ra h
    omega
  obtain ⟨e, rfl, he⟩ := ho1 hem'
  simp only [ho, Std.bind_ok, ok_or_eq, branch_ok_eq, location_gt_eq]
  by_cases hen : n.val < e.val
  · simp only [hen, decide_true, ite_true]
    refine bad _ _ fun ra h => ?_
    obtain ⟨h1, h2, -⟩ := facts ra h
    omega
  simp only [hen, decide_false, Bool.false_eq_true, ite_false]
  have hse : s.val < e.val := by
    rw [he]; exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hne)
  by_cases hnm : n.val ≤ m.1.val
  swap
  · obtain ⟨er, her⟩ := blueprint_err n s e I b m hm (by omega) hse (by omega)
    simp only [her, Std.bind_ok, core.result.Result.map_err,
      merkle.proof.Proof.reconstruct_root_inner.closure.Insts.CoreOpsFunctionFnOnceTupleErrorReconstructionError.call_once,
      bind_tc_ok, Std.bind_tc_eq, branch_err_eq, from_residual_err_eq]
    refine bad _ _ fun ra h => ?_
    obtain ⟨h1, h2, -⟩ := facts ra h
    omega
  obtain ⟨l, hp, valid⟩ := hpeaks m hm hnm
  have hpF := (peaksF_iff law n l).mp hp
  obtain ⟨_, _, -, -, run, small⟩ := peaks_some_run ret n l hp
  obtain ⟨rb, hrb, hrb1, hrb2⟩ := blueprint_eq law ret n s e I l b hb hp valid small hse (by omega)
  by_cases hI : I.val ≤ l.val.length
  swap
  · obtain ⟨er, rfl⟩ := hrb1 (by omega)
    simp only [hrb, Std.bind_ok, core.result.Result.map_err,
      merkle.proof.Proof.reconstruct_root_inner.closure.Insts.CoreOpsFunctionFnOnceTupleErrorReconstructionError.call_once,
      bind_tc_ok, Std.bind_tc_eq, branch_err_eq, from_residual_err_eq]
    refine bad _ _ fun ra h => ?_
    obtain ⟨-, -, peaks, _, _, _, _, _, h1, h2, -⟩ := facts ra h
    rw [hpF] at h1
    cases h1
    exact hI h2
  obtain ⟨first, last, folded, la, geo⟩ := geo_exists law l I s e n.val valid hse (by omega) hI
  obtain ⟨bp, rfl, br, bo, b1, b2, b3, b4, b5⟩ := hrb2 first last folded la hI geo
  have hlt := geo.lt; have hle := geo.le; have hfo := geo.fold; have hla := geo.listed
  have hf1 : folded ≤ first := by rw [hfo]; split <;> omega
  have hf2 : la ≤ l.val.length - last := by rw [hla]; split <;> omega
  have hS := peakSibs_length_le law s.val e.val ((l.val.drop first).take (last - first))
    (fun q hq => (validFrom_mem l.val 0 n.val valid q
      (List.mem_of_mem_drop (List.mem_of_mem_take hq))).2.1)
  have hSl : ((l.val.drop first).take (last - first)).length ≤ 64 := by
    rw [List.length_take, List.length_drop]; omega
  have htr : leadN (l.val.length - last - la) = trailN (last + la) l.val.length := by
    simp only [leadN, trailN]; split_ifs <;> omega
  obtain ⟨rs, hrs, hrs1, hrs2⟩ := spec_exists (split_eq (AI := AI) bp dv.deref (by omega)
    (by omega))
  rw [b1, b2, b3, b4, b5, htr, deref_val] at hrs1 hrs2
  simp only [hrb, Std.bind_ok, core.result.Result.map_err, branch_ok_eq, hrs]
  -- The roots of `range_root` in the layout of the range.
  have rr : ∀ ra, range.range_root (NI AI HI) AE { hasher, family := () } n I s
      (UScalar.cast .U64 els.len) els dv.deref false (alloc.vec.Vec.new (Std.U64 × D)) =
        ok (.Ok ra, alloc.vec.Vec.new (Std.U64 × D)) ↔
      headN l.val.length first last folded la ≤ dv.val.length ∧
      ∃ ds, rebuildPeaksN law ae s.val e.val els.val
          (dv.val.drop (headN l.val.length first last folded la)) l.val first last 0 =
            some (ds, dv.val.length - headN l.val.length first last folded la) ∧
        (foldPeaksN law (listN l.val.length first last folded la dv.val ds)
          (foldCountN folded I.val)).map (commitF law n I) = some ra := by
    intro ra
    constructor
    · intro h
      obtain ⟨-, -, peaks, f', l', fo', la', ds, h1, h2, h3, h4, h5, h6⟩ := facts ra h
      rw [hpF] at h1
      cases h1
      rw [← he] at h3 h5
      obtain ⟨rfl, rfl, rfl, rfl⟩ := geo.unique law h3
      exact ⟨h4, ds, h5, h6⟩
    · rintro ⟨h1, ds, h2, h3⟩
      have hee : e.val = s.val + (UScalar.cast .U64 els.len).val := by rw [hcnt]; exact he
      refine range_root_ok law ae n I s _ els dv.deref l hpF small valid (by omega) (by omega) hI
        hcnt.symm first last folded la (by rw [← hee]; exact geo) ds ?_ ?_ ra ?_
      · rw [deref_val]; exact h1
      · rw [deref_val, ← hee]; exact h2
      · rw [deref_val]; exact h3
  by_cases hD : dv.val.length = leadN folded + (first - folded) + la +
      trailN (last + la) l.val.length +
        (peakSibs law s.val e.val ((l.val.drop first).take (last - first))).length
  swap
  · obtain ⟨er, rfl⟩ := hrs2 hD
    simp only [branch_err_eq, Std.bind_ok, from_residual_err_eq]
    refine bad _ _ fun ra h => ?_
    obtain ⟨h1, ds, h2, -⟩ := (rr ra).mp h
    have := rebuildPeaksN_cursor law ae _ _ _ _ _ _ hle _ _ _ _ _ rfl h2
    simp only [headN] at this h1
    omega
  obtain ⟨p, rfl, p1, p2, p3, p4, p5⟩ := hrs1 hD
  simp only [branch_ok_eq, Std.bind_ok, hem]
  obtain ⟨pf, pa, paf, ps, psi⟩ := p
  simp only at p1 p2 p3 p4 p5 ⊢
  have hhead : headN l.val.length first last folded la =
      leadN folded + (first - folded) + la + trailN (last + la) l.val.length := rfl
  have hpa : pa.val.length = first - folded := by
    rw [p2, List.length_take, List.length_drop]; omega
  have hpaf : paf.val.length = la := by
    rw [p3, List.length_take, List.length_drop]; omega
  have hpsi : psi.val.length = dv.val.length - headN l.val.length first last folded la := by
    rw [p5, List.length_drop, hhead]
  have hlead : pf.toList.length = leadN folded := by
    rw [p1, List.length_take]; omega
  have htrail : ps.toList.length = trailN (last + la) l.val.length := by
    rw [p4, List.length_take, List.length_drop]; omega
  have hroom : pf.toList.length + pa.val.length + (last - first) + paf.val.length +
      ps.toList.length ≤ 64 := by
    rw [hlead, hpa, hpaf, htrail]
    simp only [leadN, trailN]
    split_ifs <;> omega
  -- The root of the buffer is the root of the layout.
  have fin : ∀ l0 : List D, l0 = pf.toList ++ pa.val → ∀ ra,
      (∃ ds c', rebuildPeaksN law ae s.val e.val els.val psi.val l.val first last (0#usize).val =
          some (ds, c') ∧ c' = psi.val.length ∧
        (foldPeaksN law (l0 ++ ds ++ paf.val ++ ps.toList)
          (foldCountN bp.fold_prefix.val.length I.val)).map (commitF law n I) = some ra) ↔
      range.range_root (NI AI HI) AE { hasher, family := () } n I s
        (UScalar.cast .U64 els.len) els dv.deref false (alloc.vec.Vec.new (Std.U64 × D)) =
          ok (.Ok ra, alloc.vec.Vec.new (Std.U64 × D)) := by
    intro l0 hl0 ra
    rw [rr ra, b1, hpsi, p5, ← hhead]
    have hlist : ∀ ds, l0 ++ ds ++ paf.val ++ ps.toList =
        listN l.val.length first last folded la dv.val ds := by
      intro ds
      rw [listN, hl0, p1, p2, p3, p4, List.take_add]
      congr 1
      simp only [hhead, trailN]
      split_ifs
      · congr 2
      · simp
    simp only [hlist]
    constructor
    · rintro ⟨ds, c', h1, rfl, h3⟩
      exact ⟨by rw [hhead]; omega, ds, h1, h3⟩
    · rintro ⟨-, ds, h1, h3⟩
      exact ⟨ds, _, h1, rfl, h3⟩
  -- The elements are read from the start of the first overlapping peak.
  have hfl : first < l.val.length := by omega
  obtain ⟨x, hx⟩ := validFrom_drop l.val 0 n.val first valid
  have hxs : x ≤ s.val := by
    obtain ⟨h1, h2⟩ := rh_first_holds l.val n.val s.val valid (by omega) first geo.before geo.holds
    have h3 := hx
    rw [List.drop_eq_getElem_cons hfl] at h3
    rw [← h3.1]; exact h2
  have hyx : Yields EInst.iteratorInst it (els.val.drop (readN s.val e.val x)) := by
    rw [show readN s.val e.val x = 0 by simp only [readN]; omega]
    exact hy
  have hend : ∀ x, ValidFrom (l.val.drop last) x n.val → e.val ≤ x := by
    intro x hx
    by_cases h : last < l.val.length
    · rw [List.drop_eq_getElem_cons h] at hx
      rw [← hx.1]; exact geo.after h
    · rw [List.drop_of_length_le (by omega)] at hx
      simp only [ValidFrom] at hx
      omega
  have h0 : Holds (Std.Array.repeat 64#usize em) 0#usize [] := ⟨by simp, by simp⟩
  simp only [br]
  rcases pf with _ | digest
  · simp only [slice_iter_eq, zip_eq, Std.bind_ok, vec_into_iter_eq]
    obtain ⟨a1, i1, bk, bk1, bk2, hl1, hh1, hbk, hbk1⟩ := loop0_eq (AI := AI) (HI := HI)
      HI.commonware_cryptographyDigestInst LB IInst EInst bp.prefix_active_peaks.deref pa
      (by rw [deref_val, b2, hpa]) _ 0 _ _ [] (fun a => a) (fun i => i) (fun o => o) rfl h0
      (by simp only [List.length_nil]; omega) (fun _ => rfl) (fun _ => rfl)
    simp only [hl1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨res, col, h1, h2⟩ := loop1_eq HI.commonware_cryptographyDigestInst LB IInst EInst law ret ae
      lb hroot { start := (s, ()), «end» := (e, ()) } els.val he.symm psi paf l.val first last n.val hle
      run.nodes bp.range_peaks bo hend (by scalar_tac) (n, ()) bp.leaves I bp.fold_prefix bp.prefix_active_peaks
      bp.range_peaks bp.after_peaks bp.suffix_peaks bp.siblings ps (by rw [b3, hpaf])
      _ first x it 0#usize (alloc.vec.Vec.new Std.U8) a1 i1 ([] ++ pa.val.drop 0) bk (fun a => a) bk1 (fun i => i) bk2
      rfl (le_refl _) (by omega) hx hyx hh1
      (by
        simp only [List.drop_zero, List.length_append, List.length_nil, List.length_singleton, hpa, hpaf]
          at hroom hlead ⊢
        omega)
      (Or.inr hlt) hbk hbk1 (fun _ => rfl) (fun _ => rfl)
    rw [Nat.sub_self] at h1
    exact ⟨res, col, h1, fun ra => (h2 ra).trans (fin _ (by rw [List.drop_zero]; rfl) ra)⟩
  · obtain ⟨a0, i0, he0, hh0⟩ := push_eq (AI := AI) (HI := HI) HI.commonware_cryptographyDigestInst LB
      IInst EInst _ _ _ digest h0 (by simp)
    simp only [he0, slice_iter_eq, zip_eq, Std.bind_ok, vec_into_iter_eq, uncurry_apply_pair]
    have hroom' : 1 + pa.val.length + (last - first) + paf.val.length + ps.toList.length ≤ 64 := hroom
    obtain ⟨a1, i1, bk, bk1, bk2, hl1, hh1, hbk, hbk1⟩ := loop2_eq (AI := AI) (HI := HI)
      HI.commonware_cryptographyDigestInst LB IInst EInst bp.prefix_active_peaks.deref pa
      (by rw [deref_val, b2, hpa]) _ 0 _ _ ([] ++ [digest]) (fun a => a) (fun i => i) (fun o => o) rfl
      hh0 (by simp only [List.length_append, List.length_nil, List.length_singleton]; omega)
      (fun _ => rfl) (fun _ => rfl)
    simp only [hl1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨res, col, h1, h2⟩ := loop3_eq HI.commonware_cryptographyDigestInst LB IInst EInst law ret ae
      lb hroot { start := (s, ()), «end» := (e, ()) } els.val he.symm psi paf l.val first last n.val hle
      run.nodes bp.range_peaks bo hend (by scalar_tac) (n, ()) bp.leaves I bp.fold_prefix bp.prefix_active_peaks
      bp.range_peaks bp.after_peaks bp.suffix_peaks bp.siblings ps (by rw [b3, hpaf])
      a0 i0 0#usize (Std.Array.repeat 64#usize em)
      _ first x it 0#usize (alloc.vec.Vec.new Std.U8) a1 i1 ([] ++ [digest] ++ pa.val.drop 0) bk (fun a => a) bk1 (fun i => i) bk2
      rfl (le_refl _) (by omega) hx hyx hh1
      (by
        simp only [List.drop_zero, List.length_append, List.length_nil, List.length_singleton, hpa, hpaf]
          at hroom hlead ⊢
        omega)
      (Or.inr hlt) hbk hbk1 (fun _ => rfl) (fun _ => rfl)
    rw [Nat.sub_self] at h1
    exact ⟨res, col, h1, fun ra => (h2 ra).trans (fin _ (by rw [List.drop_zero]; rfl) ra)⟩

omit ret lb hroot in
/-- A `LeafBytes` of production over `AsRef<[u8]>` returns the bytes the model reads. -/
theorem leafBytes_agree {AR : core.convert.AsRef E (Slice Std.U8)} (ar : ∀ e, ∃ s, AR.as_ref e = ok s)
    (v : E) (scr : alloc.vec.Vec Std.U8) :
    ∃ scr', (merkle.proof.LeafBytes.Blanket AR).as_bytes v scr =
      ok (elemF (leafBytes_blanket ar) v, scr') := by
  refine ⟨scr, ?_⟩
  rw [elemF_blanket ar]
  have h := Classical.choose_spec (ar v)
  obtain ⟨s, hs⟩ : ∃ s, s = Classical.choose (ar v) := ⟨_, rfl⟩
  rw [← hs] at h ⊢
  simp only [merkle.proof.LeafBytes.Blanket.as_bytes, h, Std.bind_ok]

include ret hroot in
/-- On a nonempty iterator and valid peaks, production's `verify_range_inclusion` returns, and it
accepts exactly the roots that match one `range_root` returns. -/
theorem verify_range_inclusion_iff {AR : core.convert.AsRef E (Slice Std.U8)}
    (ar : ∀ e, ∃ s, AR.as_ref e = ok s) (proof : merkle.proof.Proof F D)
    (eq_ok : ∀ a b, ∃ v, HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
      a b = ok v)
    (start : merkle.location.Location F) (elements : T4) (root : D) (it : II) (els : Slice E)
    (hit : IInst.into_iter elements = ok it) (hlen : EInst.len it = ok els.len)
    (hne : els.length ≠ 0) (hy : Yields EInst.iteratorInst it els.val)
    (hpeaks : PeaksValid AI HI hasher proof.leaves.1) :
    ∃ b, merkle.proof.Proof.verify_range_inclusion AI.FamilyInst HI.commonware_cryptographyDigestInst HI AR IInst
        EInst proof hasher start elements root = ok b ∧
      (b = true ↔ ∃ r, range.range_root (NI AI HI)
          (merkle.formal.environment.proof.LeafBytes.Blanket AR) { hasher, family := () }
          proof.leaves.1 proof.inactive_peaks start.1 (UScalar.cast .U64 els.len) els
          proof.digests.deref false (alloc.vec.Vec.new (Std.U64 × D)) =
            ok (.Ok r, alloc.vec.Vec.new (Std.U64 × D)) ∧
        HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
          root r = ok true) := by
  obtain ⟨res, col, h1, h2⟩ := reconstruct_root_inner_eq_range_root law ret
    (merkle.proof.LeafBytes.Blanket AR) IInst EInst (leafBytes_blanket ar) (leafBytes_agree ar) hroot
    proof start elements it els hit hlen hne hy hpeaks
  unfold merkle.proof.Proof.verify_range_inclusion merkle.proof.Proof.verify_range_inclusion_leaves
  simp only [h1, Std.bind_ok, uncurry_apply_pair]
  cases res with
  | Ok r =>
    obtain ⟨v, hv⟩ := eq_ok root r
    refine ⟨v, hv, fun h => ⟨r, (h2 r).mp rfl, by rw [hv, h]⟩, ?_⟩
    rintro ⟨r', h3, h4⟩
    have h5 := (h2 r').mpr h3
    simp only [core.result.Result.Ok.injEq] at h5
    subst h5
    rw [hv] at h4
    simpa using h4
  | Err e =>
    refine ⟨false, rfl, fun h => by simp at h, ?_⟩
    rintro ⟨r', h3, -⟩
    have h5 := (h2 r').mpr h3
    simp at h5

include law ae in
/-- A root of `range_root` needs valid peaks, so completeness needs no assumption on the family's peaks. -/
theorem peaksValid_of_range_root (n : Std.U64) (I : Std.Usize) (s count : Std.U64) (els : Slice E)
    (digests : Slice D) (r : D) (u : alloc.vec.Vec (Std.U64 × D))
    (h : range.range_root (NI AI HI) AE { hasher, family := () } n I s count els digests false
      (alloc.vec.Vec.new (Std.U64 × D)) = ok (.Ok r, u)) : PeaksValid AI HI hasher n := by
  obtain ⟨peaks, _, _, _, _, _, -, h1, -, h2, -⟩ := range_root_facts law ae _ _ _ _ _ _ _ _ h
  exact fun _ _ _ => ⟨peaks, (peaksF_iff law n peaks).mpr h1, h2⟩

include ret hroot in
/-- Production's `verify_range_inclusion` accepts a nonempty range when `range_root` gives a root that
`eq` matches with `root`, for any family. -/
theorem verify_range_inclusion_true {AR : core.convert.AsRef E (Slice Std.U8)}
    (ar : ∀ e, ∃ s, AR.as_ref e = ok s) (proof : merkle.proof.Proof F D)
    (start : merkle.location.Location F) (elements : T4) (root r : D) (it : II) (els : Slice E)
    (hit : IInst.into_iter elements = ok it) (hlen : EInst.len it = ok els.len)
    (hne : els.length ≠ 0) (hy : Yields EInst.iteratorInst it els.val)
    (u : alloc.vec.Vec (Std.U64 × D))
    (hr : range.range_root (NI AI HI) (merkle.formal.environment.proof.LeafBytes.Blanket AR)
      { hasher, family := () } proof.leaves.1 proof.inactive_peaks start.1
      (UScalar.cast .U64 els.len) els proof.digests.deref false (alloc.vec.Vec.new (Std.U64 × D)) =
        ok (.Ok r, u))
    (heq : HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
      root r = ok true) :
    merkle.proof.Proof.verify_range_inclusion AI.FamilyInst HI.commonware_cryptographyDigestInst HI AR IInst
      EInst proof hasher start elements root = ok true := by
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := range_root_facts law (leafBytes_blanket ar) _ _ _ _ _ _ _ _ hr
  obtain ⟨res, col, h1, h2⟩ := reconstruct_root_inner_eq_range_root law ret
    (merkle.proof.LeafBytes.Blanket AR) IInst EInst (leafBytes_blanket ar) (leafBytes_agree ar) hroot
    proof start elements it els hit hlen hne hy
    (peaksValid_of_range_root law (leafBytes_blanket ar) _ _ _ _ _ _ _ _ hr)
  obtain rfl := (h2 r).mpr hr
  unfold merkle.proof.Proof.verify_range_inclusion merkle.proof.Proof.verify_range_inclusion_leaves
  simp only [h1, Std.bind_ok, uncurry_apply_pair, heq]

/-! ## The iterators that production's callers pass -/

include ret hroot in
/-- `verify_range_inclusion_iff` for a slice of elements. -/
theorem verify_range_inclusion_slice {AR : core.convert.AsRef E (Slice Std.U8)}
    (ar : ∀ e, ∃ s, AR.as_ref e = ok s) (proof : merkle.proof.Proof F D)
    (eq_ok : ∀ a b, ∃ v, HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
      a b = ok v)
    (start : merkle.location.Location F) (els : Slice E) (root : D) (hne : els.length ≠ 0)
    (hpeaks : PeaksValid AI HI hasher proof.leaves.1) :
    ∃ b, merkle.proof.Proof.verify_range_inclusion AI.FamilyInst HI.commonware_cryptographyDigestInst HI
        (Shared0T.Insts.CoreConvertAsRef AR)
        (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter E)
        (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT E)
        proof hasher start els root = ok b ∧
      (b = true ↔ ∃ r, range.range_root (NI AI HI)
          (merkle.formal.environment.proof.LeafBytes.Blanket AR) { hasher, family := () }
          proof.leaves.1 proof.inactive_peaks start.1 (UScalar.cast .U64 els.len) els
          proof.digests.deref false (alloc.vec.Vec.new (Std.U64 × D)) =
            ok (.Ok r, alloc.vec.Vec.new (Std.U64 × D)) ∧
        HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
          root r = ok true) := by
  rw [Shared0T.Insts.CoreConvertAsRef_eq]
  exact verify_range_inclusion_iff law ret _ _ hroot ar proof eq_ok start els root
    { slice := els, i := 0 } els rfl
    (by simp [core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT,
      core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT.len]) hne
    (yields_slice els _ 0 rfl) hpeaks

omit law ret lb hroot in
/-- The iterator over a one-element array, as `verify_element_inclusion` passes it, yields the
element. -/
theorem yields_singleton (x : E) :
    Yields (core.array.iter.IntoIter.Insts.CoreIterTraitsExact_sizeExactSizeIterator E
      1#usize).iteratorInst ⟨Array.make 1#usize [x], 0⟩ [x] := by
  refine .step (it' := ⟨Array.make 1#usize [x], 1⟩) ?_ (.done (it' := ⟨Array.make 1#usize [x], 1⟩) ?_)
  · rfl
  · rfl

end Main

end commonware_storage.merkle.formal.range_bridge
