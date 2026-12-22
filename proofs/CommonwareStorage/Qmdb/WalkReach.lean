module

public import CommonwareStorage.Qmdb.WalkFloor

/-! # The walk decides what `Walk::reachable` counts

Proves `walk_keeps_floor` of `floor/formal/claims.rs`. `reachN` is what production's
`Walk::reachable` computes (`reachable_spec`); `drive_loop_reach` shows that, on active
updates all below the walk's end, the driver's loop decides at most `reachN` of them and at least
as many as the policy lets it. The floor invariant comes from `drive_loop_spec` in
`WalkFloor.lean`. Checked; nothing here is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

namespace commonware_storage.qmdb.floor.formal.reach_proof
open commonware_storage.qmdb.floor.formal

/-- What `Walk::reachable` counts, over naturals: the candidates from index `c` on that a walk
with floor `F`, skips `S` and `E - c` entries left reaches. -/
def reachN (l : List Std.U64) (E F S c : Nat) : Nat :=
  if h : c < l.length ∧ c < E then
    if S < (l[c]'h.1).val - F then c
    else reachN l E ((l[c]'h.1).val + 1) (S - ((l[c]'h.1).val - F)) (c + 1)
  else c
termination_by l.length - c

theorem reachN_ge (l : List Std.U64) (E F S c : Nat) : c ≤ reachN l E F S c := by
  unfold reachN
  split
  · split
    · omega
    · have := reachN_ge l E ((l[c]'(by omega)).val + 1) (S - ((l[c]'(by omega)).val - F)) (c + 1)
      omega
  · omega
termination_by l.length - c
decreasing_by omega

theorem reachN_step (l : List Std.U64) (E F S c : Nat) (h : c < l.length ∧ c < E) :
    reachN l E F S c = if S < (l[c]'h.1).val - F then c
      else reachN l E ((l[c]'h.1).val + 1) (S - ((l[c]'h.1).val - F)) (c + 1) := by
  rw [reachN]; simp [h]

theorem reachN_stop (l : List Std.U64) (E F S c : Nat) (h : ¬(c < l.length ∧ c < E)) :
    reachN l E F S c = c := by
  rw [reachN]; simp [h]

theorem ex_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

/-- The candidates that `Walk::reachable` has left to visit from index `count` on, of which it takes
at most `n`: production's `candidates.iter().take(self.entries)`. -/
abbrev left (active : Slice Std.U64) (count : Nat) (n : Std.Usize) :
    core.iter.adapters.take.Take (core.slice.iter.Iter Std.U64) := ⟨⟨active, count⟩, n⟩

theorem left_next_none (active : Slice Std.U64) (count : Nat) (n : Std.Usize)
    (h : ¬(count < active.val.length ∧ 0 < n.val)) :
    ∃ it, core.iter.adapters.take.IteratorTake.next
      (core.iter.traits.iterator.IteratorSliceIter Std.U64) (left active count n) =
        ok (none, it) := by
  unfold core.iter.adapters.take.IteratorTake.next
  by_cases hn : n.val = 0
  · exact ⟨left active count n, by simp [hn]⟩
  · have hc : ¬ count < active.val.length := fun hc => h ⟨hc, by omega⟩
    obtain ⟨n', hn', _⟩ := ex_of_spec (UScalar.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
    simp [hn, hn', core.slice.iter.IteratorSliceIter.next, hc]

theorem left_next_some (active : Slice Std.U64) (count : Nat) (n : Std.Usize)
    (hc : count < active.val.length) (hn : 0 < n.val) :
    ∃ n' : Std.Usize, n'.val = n.val - 1 ∧
      core.iter.adapters.take.IteratorTake.next
        (core.iter.traits.iterator.IteratorSliceIter Std.U64) (left active count n) =
          ok (some (active.val[count]'hc), left active (count + 1) n') := by
  obtain ⟨n', hn', hv⟩ := ex_of_spec (UScalar.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
  refine ⟨n', by scalar_tac, ?_⟩
  unfold core.iter.adapters.take.IteratorTake.next
  have : ¬ n.val = 0 := by omega
  simp [this, hn', core.slice.iter.IteratorSliceIter.next, hc]
  rfl

theorem reachable_loop_spec (E : Std.Usize) (active : Slice Std.U64) (F S : Std.U64)
    (count n : Std.Usize) (hn : n.val = E.val - count.val) (hasc : Asc active.val 0)
    (hF : AtLeast active.val count.val F.val)
    (hmax : ∀ j (h : j < active.val.length), (active.val[j]'h).val < U64.max) :
    Walk.reachable_loop (left active count.val n) false F S count ⦃ r =>
      r.val = reachN active.val E.val F.val S.val count.val ⦄ := by
  unfold Walk.reachable_loop
  by_cases hin : count.val < active.val.length ∧ 0 < n.val
  · obtain ⟨hlt, hpos⟩ := hin
    have hE : count.val < E.val := by omega
    obtain ⟨n', hn', hnext⟩ := left_next_some active count.val n hlt hpos
    have hge : F.val ≤ (active.val[count.val]'hlt).val := hF _ hlt le_rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hnext, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    rw [reachN_step _ _ _ _ _ ⟨hlt, hE⟩]
    step as ⟨gap, gap_post⟩
    by_cases hg : gap > S
    · have : S.val < (active.val[count.val]'hlt).val - F.val := by scalar_tac
      simp [hg, this]
    · have hg' : ¬ S.val < (active.val[count.val]'hlt).val - F.val := by scalar_tac
      have := hmax _ hlt
      simp only [hg, ↓reduceIte, hg']
      step as ⟨sk, sk_post⟩
      step as ⟨fl, fl_post⟩
      simp only [↓reduceIte, bind_ok]
      step as ⟨c1, c1_post⟩
      have hc1 : c1.val = count.val + 1 := by scalar_tac
      have ih := reachable_loop_spec E active fl sk c1 n' (by omega) hasc
        (by
          intro j hj hij
          have := asc_lt hasc (j - count.val - 1) count.val (by omega)
          have e : count.val + (j - count.val - 1) + 1 = j := by omega
          simp only [e] at this
          rw [fl_post]; scalar_tac)
        hmax
      rw [hc1] at ih
      have e1 : fl.val = (active.val[count.val]'hlt).val + 1 := by scalar_tac
      have e2 : sk.val = S.val - ((active.val[count.val]'hlt).val - F.val) := by scalar_tac
      rw [e1, e2] at ih
      exact ih
  · obtain ⟨it, hnext⟩ := left_next_none active count.val n hin
    rw [reachN_stop]
    · simp [hnext, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    intro h; exact hin ⟨h.1, by omega⟩
termination_by active.val.length - count.val
decreasing_by all_goals omega

/-- `Walk::reachable` counts what `reachN` does. -/
theorem reachable_spec {F : Type _} {Clause0_peaks_ty : Type _} {Clause0_nodes_to_pin_ty : Type _}
    {Clause0_parent_heights_ty : Type _}
    (merkleFamilyInst : merkle.Family F Clause0_peaks_ty Clause0_nodes_to_pin_ty
      Clause0_parent_heights_ty)
    (w : Walk F) (active : Slice Std.U64) (hasc : Asc active.val 0)
    (hF : AtLeast active.val 0 w.floor.1.val)
    (hmax : ∀ j (h : j < active.val.length), (active.val[j]'h).val < U64.max) :
    ∃ n, Walk.reachable merkleFamilyInst w active = ok n ∧
      n.val = reachN active.val w.entries.val w.floor.1.val w.skips.val 0 := by
  obtain ⟨n, h, hv⟩ := ex_of_spec (reachable_loop_spec w.entries active w.floor.1 w.skips
    0#usize w.entries (by simp) hasc (by simpa using hF) hmax)
  refine ⟨n, ?_, by simpa using hv⟩
  unfold Walk.reachable
  simp only [location_deref_eq, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.take.trait_default,
    core.iter.traits.iterator.Iterator.take.default]
  simpa using h

theorem drive_loop_reach {F : Type _} {Clause0_peaks_ty : Type _} {Clause0_nodes_to_pin_ty : Type _}
    {Clause0_parent_heights_ty : Type _}
    (merkleFamilyInst : merkle.Family F Clause0_peaks_ty Clause0_nodes_to_pin_ty
      Clause0_parent_heights_ty)
    (active : Slice Std.U64) (stop E : Std.Usize) (hasc : Asc active.val 0)
    (w : Walk F) (decided : Std.Usize) (hE : w.entries.val + decided.val = E.val)
    (h2 : w.floor.1.val ≤ w.«end».1.val)
    (h5 : AtLeast active.val decided.val w.floor.1.val)
    (hall : ∀ j (h : j < active.val.length), (active.val[j]'h).val < w.«end».1.val) :
    formal.environment.harness.drive_loop merkleFamilyInst active stop w decided ⦃ r =>
      r.2.val ≤ reachN active.val E.val w.floor.1.val w.skips.val decided.val ∧
      min (reachN active.val E.val w.floor.1.val w.skips.val decided.val) stop.val ≤ r.2.val ⦄ := by
  rw [formal.environment.harness.drive_loop]
  by_cases hEn : w.entries > 0#usize
  · simp only [hEn, ↓reduceIte]
    by_cases hD : decided ≥ active.len
    · simp only [hD, ↓reduceIte]
      have hfe : w.floor.1 ≤ w.«end».1 := (UScalar.le_equiv _ _).2 h2
      step with walk_exhaust_spec merkleFamilyInst w hfe as ⟨walk2, p1, p2, p3, p4⟩
      have hs : reachN active.val E.val w.floor.1.val w.skips.val decided.val = decided.val :=
        reachN_stop _ _ _ _ _ (by intro h; have := h.1; simp only [Slice.len] at hD; scalar_tac)
      simp only [hs]; omega
    · simp only [hD, ↓reduceIte]
      have hlt : decided.val < active.val.length := by simp only [Slice.len] at hD; scalar_tac
      step as ⟨i1, i1_post⟩
      simp only [location_deref_eq, bind_ok]
      have hi1 : i1.val < w.«end».1.val := by rw [i1_post]; exact hall _ hlt
      have hni : ¬ i1 ≥ w.«end».1 := fun h => by have := (UScalar.le_equiv _ _).1 h; omega
      simp only [hni, ↓reduceIte, location_new_eq, bind_ok]
      have hfi : w.floor.1.val ≤ i1.val := by rw [i1_post]; exact h5 _ hlt le_rfl
      have hdE : decided.val < E.val := by have := (UScalar.lt_equiv _ _).1 hEn; simp at this; omega
      rw [reachN_step _ _ _ _ _ ⟨hlt, hdE⟩]
      unfold Walk.reach
      simp only [location_deref_eq, mkLoc_fst, bind_ok]
      step as ⟨gap, gap_post⟩
      simp only [← i1_post]
      by_cases hg : gap > w.skips
      · have hg' : w.skips.val < i1.val - w.floor.1.val := by
          have := (UScalar.lt_equiv _ _).1 hg; omega
        simp only [hg, ↓reduceIte]
        step*
      · have hg' : ¬ w.skips.val < i1.val - w.floor.1.val := by
          intro h; exact hg ((UScalar.lt_equiv _ _).2 (by omega))
        simp only [hg, ↓reduceIte, hg']
        step as ⟨sk, sk_post, sk_post1⟩
        simp only [↓reduceIte]
        have hge := reachN_ge active.val E.val (i1.val + 1) (w.skips.val - (i1.val - w.floor.1.val))
          (decided.val + 1)
        by_cases hs : decided = stop
        · simp only [hs, ↓reduceIte, WP.spec_ok]
          subst hs
          omega
        · simp only [hs, ↓reduceIte]
          unfold Walk.decide
          have hi1max : (mkLoc F i1).1.val + (1#u64).val ≤ U64.max := by
            have := u64_le_max w.«end».1; simp only [mkLoc_fst]; scalar_tac
          step as ⟨e1, e1_post⟩
          step with location_add_assign_spec merkleFamilyInst (mkLoc F i1) 1#u64 hi1max as ⟨f1, f1_post⟩
          simp only [mkLoc_fst] at f1_post
          step as ⟨d1, d1_post⟩
          have hpos : 0 < w.entries.val := by have := (UScalar.lt_equiv _ _).1 hEn; simpa using this
          have ih := drive_loop_reach merkleFamilyInst active stop E hasc
            { floor := f1, «end» := w.«end», entries := e1, skips := sk } d1
            (by show e1.val + d1.val = E.val; omega) (by show f1.1.val ≤ w.«end».1.val; omega)
            (by
              intro j hj hij
              have := asc_lt hasc (j - decided.val - 1) decided.val (by omega)
              have e : decided.val + (j - decided.val - 1) + 1 = j := by omega
              simp only [e] at this
              show f1.1.val ≤ _; rw [f1_post, i1_post]; omega)
            (by simpa using hall)
          simp only at ih
          rw [f1_post, sk_post, gap_post, d1_post] at ih
          exact ih
  · simp only [hEn, ↓reduceIte, WP.spec_ok]
    have h0 : w.entries.val = 0 := by
      have : ¬ 0 < w.entries.val := fun h => hEn ((UScalar.lt_equiv _ _).2 (by simpa using h))
      omega
    have hs : reachN active.val E.val w.floor.1.val w.skips.val decided.val = decided.val :=
      reachN_stop _ _ _ _ _ (by intro h; have := h.2; omega)
    simp only [hs]; omega
termination_by active.val.length - decided.val
decreasing_by all_goals scalar_decr_tac

theorem spec_and {α : Type} {m : Result α} {P Q : α → Prop} (h1 : m ⦃ r => P r ⦄)
    (h2 : m ⦃ r => Q r ⦄) : m ⦃ r => P r ∧ Q r ⦄ := by
  cases m <;> simp_all

end commonware_storage.qmdb.floor.formal.reach_proof

namespace commonware_storage.qmdb.floor.formal
open reach_proof

theorem walk_keeps_floor_true {F : Type _} {Clause0_peaks_ty : Type _}
    {Clause0_nodes_to_pin_ty : Type _} {Clause0_parent_heights_ty : Type _}
    (merkleFamilyInst : merkle.Family F Clause0_peaks_ty Clause0_nodes_to_pin_ty
      Clause0_parent_heights_ty)
    (input : claims.inputs.WalkKeepsFloor) :
    claims.walk_keeps_floor merkleFamilyInst input ⦃ r => r = true ⦄ := by
  obtain ⟨floor, tip, entries, skips, active, stop⟩ := input
  unfold claims.walk_keeps_floor
  dsimp only
  generalize alloc.vec.Vec.deref active = active
  by_cases hgt : floor > tip
  · simp only [hgt, ↓reduceIte, WP.spec_ok]
  simp only [hgt, ↓reduceIte]
  step as ⟨b, hb⟩
  by_cases hbt : b = true
  swap
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  simp only [hbt, ↓reduceIte]
  have hasc := hb.mp hbt
  have hft : (mkLoc F floor).1 ≤ (mkLoc F tip).1 := not_lt.mp hgt
  obtain ⟨w0, hw0, n1, n2, n3, n4, n5⟩ :=
    ex_of_spec (walk_new_spec merkleFamilyInst (mkLoc F floor) (mkLoc F tip) entries skips hft)
  have n1' : w0.floor.1 = floor := by rw [n1, mkLoc_fst]
  step as ⟨b1, hb1⟩
  by_cases hb1t : b1 = true
  · have hal : AtLeast active.val 0 floor.val := by
      intro j hj _
      have := hb1t; rw [hb1] at this; simp at this
      simp [this] at hj
    simp only [hb1t, ↓reduceIte]
    unfold formal.environment.harness.drive
    simp only [location_new_eq, bind_ok, hw0]
    have hfl : w0.floor.1.val ≤ w0.«end».1.val := by rw [n1']; exact (UScalar.le_equiv _ _).1 n2
    have hds := drive_loop_spec merkleFamilyInst active stop floor tip hasc w0 0#usize
      (by rw [n1']) hfl ((UScalar.le_equiv _ _).1 n3) (by simp) (by simpa [n1'] using hal)
    have hall : ∀ j (h : j < active.val.length), (active.val[j]'h).val < w0.«end».1.val := by
      intro j hj; have := hb1t; rw [hb1] at this; simp at this; simp [this] at hj
    obtain ⟨n, hrn, hnv⟩ := reachable_spec merkleFamilyInst w0 active hasc (by simpa [n1'] using hal)
      (fun j h => by have := hall j h; have := u64_le_max w0.«end».1; omega)
    have hdr := drive_loop_reach merkleFamilyInst active stop w0.entries hasc w0 0#usize (by simp)
      hfl (by simpa [n1'] using hal) hall
    step with spec_and hds hdr as ⟨walk2, decided, r1, r2, r3, r4, r5, r6, q1, q2⟩
    rw [← hnv] at q1 q2
    have c1 : floor ≤ walk2.floor.1 := (UScalar.le_equiv _ _).2 r1
    have c2 : walk2.floor.1 ≤ walk2.«end».1 := (UScalar.le_equiv _ _).2 r2
    have c3 : walk2.«end».1 ≤ tip := (UScalar.le_equiv _ _).2 r3
    have c4 : decided ≤ active.len := (UScalar.le_equiv _ _).2 (by simp only [Slice.len]; scalar_tac)
    have hdn : decided ≤ n := (UScalar.le_equiv _ _).2 q1
    have hm : core.cmp.impls.OrdUsize.min n stop ≤ decided :=
      (UScalar.le_equiv _ _).2 (by rw [core.cmp.impls.OrdUsize.min_val]; omega)
    simp only [location_deref_eq, bind_ok, c1, c2, c3, c4, ite_true, hrn, hdn, Std.lift, hm]
    split
    · simp
    · have hlt : decided.val < active.val.length := by
        have : ¬ decided = active.len := ‹_›
        have : decided.val ≠ active.len.val := fun h => this (UScalar.eq_of_val_eq h)
        simp only [Slice.len] at this; scalar_tac
      step as ⟨x, hx⟩
      have hge := r5 decided.val hlt le_rfl
      rw [← hx] at hge
      have : x ≥ walk2.floor.1 := (UScalar.le_equiv _ _).2 hge
      simp [this]
  · simp only [hb1t, Bool.false_eq_true, ↓reduceIte]
    have hne : 0 < active.val.length := by
      have := hb1t; rw [hb1] at this; simp at this; exact List.length_pos_iff.mpr this
    step as ⟨i1, hi1⟩
    by_cases hlt0 : i1 < floor
    · simp only [hlt0, ↓reduceIte, WP.spec_ok]
    simp only [hlt0, ↓reduceIte]
    have hal : AtLeast active.val 0 floor.val := by
      refine atLeast_of_first hasc hne ?_
      have : ¬ i1.val < floor.val := fun h => hlt0 ((UScalar.lt_equiv _ _).2 h)
      rw [hi1] at this; omega
    unfold formal.environment.harness.drive
    simp only [location_new_eq, bind_ok, hw0]
    have hfl : w0.floor.1.val ≤ w0.«end».1.val := by rw [n1']; exact (UScalar.le_equiv _ _).1 n2
    have hds := drive_loop_spec merkleFamilyInst active stop floor tip hasc w0 0#usize
      (by rw [n1']) hfl ((UScalar.le_equiv _ _).1 n3) (by simp) (by simpa [n1'] using hal)
    have hlast : active.len.val - 1 < active.val.length := by simp only [Slice.len]; scalar_tac
    by_cases hall : ∀ j (h : j < active.val.length), (active.val[j]'h).val < w0.«end».1.val
    · obtain ⟨n, hrn, hnv⟩ := reachable_spec merkleFamilyInst w0 active hasc (by simpa [n1'] using hal)
        (fun j h => by have := hall j h; have := u64_le_max w0.«end».1; omega)
      have hdr := drive_loop_reach merkleFamilyInst active stop w0.entries hasc w0 0#usize (by simp)
        hfl (by simpa [n1'] using hal) hall
      step with spec_and hds hdr as ⟨walk2, decided, r1, r2, r3, r4, r5, r6, q1, q2⟩
      rw [← hnv] at q1 q2
      have c1 : floor ≤ walk2.floor.1 := (UScalar.le_equiv _ _).2 r1
      have c2 : walk2.floor.1 ≤ walk2.«end».1 := (UScalar.le_equiv _ _).2 r2
      have c3 : walk2.«end».1 ≤ tip := (UScalar.le_equiv _ _).2 r3
      have c4 : decided ≤ active.len := (UScalar.le_equiv _ _).2 (by simp only [Slice.len]; scalar_tac)
      have hdn : decided ≤ n := (UScalar.le_equiv _ _).2 q1
      have hm : core.cmp.impls.OrdUsize.min n stop ≤ decided :=
        (UScalar.le_equiv _ _).2 (by rw [core.cmp.impls.OrdUsize.min_val]; omega)
      simp only [location_deref_eq, bind_ok, c1, c2, c3, c4, ite_true, hrn, hdn, Std.lift, hm]
      split
      · step*
      · have hlt : decided.val < active.val.length := by
          have : ¬ decided = active.len := ‹_›
          have : decided.val ≠ active.len.val := fun h => this (UScalar.eq_of_val_eq h)
          simp only [Slice.len] at this; scalar_tac
        step as ⟨x, hx⟩
        have hge := r5 decided.val hlt le_rfl
        rw [← hx] at hge
        have : x ≥ walk2.floor.1 := (UScalar.le_equiv _ _).2 hge
        simp only [this, ↓reduceIte]
        step*
    · step with hds as ⟨walk2, decided, r1, r2, r3, r4, r5, r6⟩
      have c1 : floor ≤ walk2.floor.1 := (UScalar.le_equiv _ _).2 r1
      have c2 : walk2.floor.1 ≤ walk2.«end».1 := (UScalar.le_equiv _ _).2 r2
      have c3 : walk2.«end».1 ≤ tip := (UScalar.le_equiv _ _).2 r3
      have c4 : decided ≤ active.len := (UScalar.le_equiv _ _).2 (by simp only [Slice.len]; scalar_tac)
      simp only [location_deref_eq, bind_ok, c1, c2, c3, c4, ite_true]
      obtain ⟨j, hj, hje⟩ : ∃ j, ∃ h : j < active.val.length,
          w0.«end».1.val ≤ (active.val[j]'h).val := by
        by_contra hc; apply hall; intro j h; by_contra h'; exact hc ⟨j, h, by omega⟩
      have hle : (active.val[j]'hj).val ≤
          (active.val[active.val.length - 1]'(by omega)).val := by
        rcases Nat.lt_or_ge j (active.val.length - 1) with h | h
        · have := asc_lt hasc (active.val.length - 1 - j - 1) j (by omega)
          have e : j + (active.val.length - 1 - j - 1) + 1 = active.val.length - 1 := by omega
          simp only [e] at this; omega
        · have e : j = active.val.length - 1 := by omega
          simp only [e]; exact le_rfl
      have hlastE : walk2.«end».1.val ≤
          (active.val[active.val.length - 1]'(by omega)).val := by omega
      split
      · step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        have e : i4.val = active.val.length - 1 := by simp only [Slice.len] at hi4; scalar_tac
        have : i5 ≥ walk2.«end».1 :=
          (UScalar.le_equiv _ _).2 (by rw [hi5]; simp only [e]; exact hlastE)
        simp [this]
      · have hlt : decided.val < active.val.length := by
          have : ¬ decided = active.len := ‹_›
          have : decided.val ≠ active.len.val := fun h => this (UScalar.eq_of_val_eq h)
          simp only [Slice.len] at this; scalar_tac
        step as ⟨x, hx⟩
        have hge := r5 decided.val hlt le_rfl
        rw [← hx] at hge
        have : x ≥ walk2.floor.1 := (UScalar.le_equiv _ _).2 hge
        simp only [this, ↓reduceIte]
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        have e : i4.val = active.val.length - 1 := by simp only [Slice.len] at hi4; scalar_tac
        have : i5 ≥ walk2.«end».1 :=
          (UScalar.le_equiv _ _).2 (by rw [hi5]; simp only [e]; exact hlastE)
        simp [this]

end commonware_storage.qmdb.floor.formal
