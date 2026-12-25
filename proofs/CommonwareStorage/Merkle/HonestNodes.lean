module

public import CommonwareStorage.Merkle.Honest
public import CommonwareStorage.Merkle.MultiEntries

/-! # The honest nodes and root, as production's range code collects them

Over every location of the structure, with no digest, production's `range.range_root` returns
the honest root and, collecting, appends every node of the honest structure with its honest
digest. It fails only with `InvalidSize` or `InvalidProof`. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal
open commonware_cryptography.formal.environment (bytes_eq same)
open commonware_storage.merkle.proof commonware_storage.merkle.formal.environment.proof
open claims.terms environment.model

variable {N D E : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N} (law : Lawful H A nodes) {AE : merkle.formal.environment.proof.LeafBytes E}
  (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))

/-- What `rebuild` collects for the honest subtree at `p` with `2 ^ n` leaves, the first at index
`f`: every node below its root, children before parents. -/
noncomputable def belowN (el : Nat → Slice Std.U8) : Std.U64 → Nat → Nat → List (Std.U64 × D)
  | _, 0, _ => []
  | p, n + 1, f =>
    belowN el (childrenN law p (n + 1)).1 n f ++
      belowN el (childrenN law p (n + 1)).2 n (f + 2 ^ n) ++
      [((childrenN law p (n + 1)).1, treeN law el (childrenN law p (n + 1)).1 n f),
        ((childrenN law p (n + 1)).2, treeN law el (childrenN law p (n + 1)).2 n (f + 2 ^ n))]

theorem belowN_length (el : Nat → Slice Std.U8) (p : Std.U64) (n f : Nat) :
    (belowN law el p n f).length = 2 ^ (n + 1) - 2 := by
  induction n generalizing p f with
  | zero => simp [belowN]
  | succ n ih =>
    simp only [belowN, List.length_append, ih, List.length_cons, List.length_nil]
    have : 0 < 2 ^ n := Nat.two_pow_pos _
    have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have h2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    omega

/-- Every node of the honest subtree is below its root or is its root. -/
theorem entriesN_below (el : Nat → Slice Std.U8) (p : Std.U64) (n f : Nat) :
    ∀ e ∈ entriesN law el p n f, e ∈ belowN law el p n f ∨ e = (p, treeN law el p n f) := by
  induction n generalizing p f with
  | zero => intro e he; right; simpa [entriesN] using he
  | succ n ih =>
    intro e he
    simp only [entriesN, List.mem_append, List.mem_singleton] at he
    simp only [belowN, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases he with (he | he) | he
    · rcases ih _ _ e he with h | h <;> tauto
    · rcases ih _ _ e he with h | h <;> tauto
    · exact Or.inr he

set_option maxHeartbeats 4000000 in
include law ae in
/-- Over inputs that hold every leaf, `rebuild`, collecting, returns the honest digest of a
subtree whose leaves are among the elements, reads no sibling and appends the nodes below it. -/
theorem rebuild_collect (pos : Std.U64) (height : Std.U32) (first : Std.U64)
    (all : range.Inputs E D) (cursor : Std.Usize) (collected : alloc.vec.Vec (Std.U64 × D))
    (scratch : bytes.bytes_mut.BytesMut)
    (full : Full all) (bound : height.val < 64)
    (inside : first.val + 2 ^ height.val ≤ all.elements.length)
    (room : collected.length + 2 ^ (height.val + 1) ≤ Usize.max) :
    range.rebuild H AE nodes pos height first all cursor true collected scratch ⦃ r =>
      r.1 = .Ok (treeN law (elemOf ae all.elements.val) pos height.val first.val, cursor) ∧
      r.2.1.val =
        collected.val ++ belowN law (elemOf ae all.elements.val) pos height.val first.val ⦄ := by
  unfold range.rebuild
  simp only [outside_eq first all.start all.end height bound, bind_tc_ok, Bind.bind, bind_ok,
    decide_eq_true_eq]
  have hfit := slice_length_le_u64 all.elements
  have hs := full.1
  have he := full.2
  have hpos := Nat.two_pow_pos height.val
  step*
  all_goals try (have hp2 := pow_halves ‹1 ≤ _› ‹_ = _ - 1›)
  all_goals first
    | ((try simp only [u64_max_val, u64_rmax] at *); scalar_tac)
    | skip
  · rw [i2_post, cast_usize_val all.elements index1 (by scalar_tac)]; scalar_tac
  · have h0 : height.val = 0 := by rw [‹height = 0#u32›]; rfl
    have hlt : first.val < all.elements.val.length := by
      have : first.val < all.elements.length := by scalar_tac
      exact this
    have hi : i2.val = first.val := by
      rw [i2_post, cast_usize_val all.elements index1 (by rw [index1_post, hs]; exact hlt),
        index1_post, hs]
      omega
    clear hpos
    simp [h0, treeN, belowN, elemOf, digest_post, s_post, t_post, hi, hlt]
  all_goals
    subst r_post
    rw [‹cf = core.ops.control_flow.ControlFlow.Continue val›] at cf_post
    simp only [core.ops.control_flow.ControlFlow.Continue.injEq] at cf_post
    subst cf_post
    try simp only
    have hp3 : 2 ^ (i.val + 1) = 2 ^ i.val + 2 ^ i.val := by rw [Nat.pow_succ]; omega
    have hp4 : 2 ^ (height.val + 1) = 2 ^ height.val + 2 ^ height.val := by
      rw [Nat.pow_succ]; omega
    have hl1 := congrArg List.length r_post1
    simp only [List.length_append, belowN_length, hp3] at hl1
    have hroom : collected.val.length + 2 ^ (height.val + 1) ≤ Usize.max := room
    have hpi := Nat.two_pow_pos i.val
    step*
  subst r1_post
  rw [‹cf1 = core.ops.control_flow.ControlFlow.Continue val1›] at cf1_post
  simp only [core.ops.control_flow.ControlFlow.Continue.injEq] at cf1_post
  subst cf1_post
  try simp only
  have hl2 := congrArg List.length r1_post1
  simp only [List.length_append, belowN_length, hp3] at hl2
  step*
  all_goals try
    (have hl3 := congrArg List.length x_post
     simp only [List.length_append, List.length_singleton] at hl3)
  all_goals first
    | (omega; done)
    | skip
  have hh : height.val = i.val + 1 := by omega
  have hc : childrenN law pos (i.val + 1) = (left, right) := by
    rw [← hh, childrenN_eq, left_post]
  have hi2 : i2.val = first.val + 2 ^ i.val := by rw [i2_post, half_post]
  rw [hh]
  simp only [treeN, belowN, hc, t_post, collected3_post, x_post, r1_post1, r_post1, hi2]
  simp
termination_by height.val
decreasing_by all_goals scalar_decr_tac

/-- What `rebuild_peaks` collects for the honest peaks: the nodes below each peak and then the
peak. -/
noncomputable def peakBelowN (el : Nat → Slice Std.U8) : List element.Peak → List (Std.U64 × D)
  | [] => []
  | pk :: rest =>
    belowN law el pk.position pk.height.val pk.start.val ++ [(pk.position, peakDigestN law el pk)] ++
      peakBelowN el rest

/-- Every node of the honest peaks is among those `rebuild_peaks` collects. -/
theorem peakEntriesN_below (el : Nat → Slice Std.U8) (ps : List element.Peak) :
    ∀ e ∈ peakEntriesN law el ps, e ∈ peakBelowN law el ps := by
  induction ps with
  | nil => intro e he; simp [peakEntriesN] at he
  | cons pk rest ih =>
    intro e he
    simp only [peakEntriesN, List.mem_append] at he
    simp only [peakBelowN, List.mem_append, List.mem_singleton, peakDigestN]
    rcases he with he | he
    · rcases entriesN_below law el _ _ _ e he with h | h <;> tauto
    · exact Or.inr (ih e he)

set_option maxHeartbeats 1000000 in
include law ae in
/-- Over inputs that hold every leaf, `rebuild_peaks`, collecting, appends the honest digests of
the peaks from `k` on to `list` and their nodes to `collected`, and reads no sibling. -/
@[local step] theorem rebuild_peaks_collect (peaks : Slice element.Peak) (k last : Std.Usize)
    (all : range.Inputs E D) (cursor : Std.Usize) (collected : alloc.vec.Vec (Std.U64 × D))
    (list : alloc.vec.Vec D) (scratch : bytes.bytes_mut.BytesMut)
    (x n : Nat) (full : Full all) (hlast : last.val = peaks.length)
    (valid : ValidFrom (peaks.val.drop k.val) x n) (inside : n ≤ all.elements.length)
    (room : collected.length + 2 * (n - x) ≤ Usize.max)
    (roomL : list.length + (peaks.length - k.val) < Usize.max) :
    range.rebuild_peaks H AE nodes peaks k last all cursor true collected list scratch ⦃ r =>
      r.1 = .Ok cursor ∧
      r.2.1.val =
        collected.val ++ peakBelowN law (elemOf ae all.elements.val) (peaks.val.drop k.val) ∧
      r.2.2.1.val =
        list.val ++ (peaks.val.drop k.val).map (peakDigestN law (elemOf ae all.elements.val)) ⦄ := by
  unfold range.rebuild_peaks
  split
  · have h1 : peaks.length ≤ k.val := by scalar_tac
    simp [List.drop_of_length_le (show peaks.val.length ≤ k.val from h1), peakBelowN]
  simp only [Slice.len]
  split
  · have h1 : peaks.length ≤ k.val := by scalar_tac
    simp [List.drop_of_length_le (show peaks.val.length ≤ k.val from h1), peakBelowN]
  have hk' : k.val < peaks.length := by scalar_tac
  have hv := validFrom_head peaks.val k.val x n hk' valid
  have hle := validFrom_le _ _ _ hv.2.2.2
  obtain ⟨hstart, hh64, hmax, hrest⟩ := hv
  have hpow : 0 < 2 ^ peaks.val[k.val].height.val := Nat.two_pow_pos _
  have hp2 : 2 ^ (peaks.val[k.val].height.val + 1) = 2 * 2 ^ peaks.val[k.val].height.val := by
    rw [Nat.pow_succ]; omega
  have hlen := belowN_length law (elemOf ae all.elements.val) peaks.val[k.val].position
    peaks.val[k.val].height.val peaks.val[k.val].start.val
  step as ⟨ peak, peak_post ⟩
  subst peak_post
  have hins : peaks.val[k.val].start.val + 2 ^ peaks.val[k.val].height.val ≤
      all.elements.length := by omega
  have hroomC : collected.length + 2 ^ (peaks.val[k.val].height.val + 1) ≤ Usize.max := by omega
  step with rebuild_collect law ae peaks.val[k.val].position peaks.val[k.val].height
    peaks.val[k.val].start all cursor collected scratch full hh64 hins hroomC
    as ⟨ r, collected1, scratch1, r1, r2 ⟩
  subst r1
  simp only [ite_true]
  have hl1 : collected1.val.length =
      collected.val.length + (2 ^ (peaks.val[k.val].height.val + 1) - 2) := by
    have := congrArg List.length r2
    simpa only [List.length_append, hlen] using this
  have hroomC' : collected.val.length + 2 * (n - x) ≤ Usize.max := room
  have hroomL' : list.val.length + (peaks.length - k.val) < Usize.max := roomL
  step*
  rw [‹cf = core.ops.control_flow.ControlFlow.Continue val›] at cf_post
  simp only [core.ops.control_flow.ControlFlow.Continue.injEq] at cf_post
  subst cf_post
  step*
  case x => exact x + 2 ^ peaks.val[k.val].height.val
  case n => exact n
  case h => omega
  case valid => rw [show i1.val = k.val + 1 by scalar_tac]; exact hrest
  case inside => exact inside
  case room =>
    rw [vec_length, collected2_post]
    simp only [List.length_append, List.length_singleton, hl1]
    omega
  case roomL =>
    rw [vec_length, list1_post]
    simp only [List.length_append, List.length_singleton]
    scalar_tac
  have hi1 : i1.val = k.val + 1 := by scalar_tac
  rw [hi1] at r_post1 r_post2
  rw [List.drop_eq_getElem_cons hk']
  simp only [peakBelowN, List.map_cons, peakDigestN]
  refine ⟨r_post, ?_, ?_⟩
  · rw [r_post1, collected2_post, r2]; simp [peakDigestN]
  · rw [r_post2, list1_post]; simp [peakDigestN]
termination_by peaks.length - k.val
decreasing_by all_goals scalar_decr_tac

omit law ae in
/-- A subtree inside a range that starts at location 0 has no sibling in its proof. -/
theorem sibling_count_full (n : Nat) : ∀ (height : Std.U32) (first s e : Std.U64),
    height.val = n → s.val = 0 → height.val < 64 → first.val + 2 ^ height.val ≤ e.val →
    range.sibling_count height first s e ⦃ r => r = 0#usize ⦄ := by
  induction n with
  | zero =>
    intro height first s e hn hs bound inside
    unfold range.sibling_count
    step*
    all_goals scalar_tac
  | succ n ih =>
    intro height first s e hn hs bound inside
    unfold range.sibling_count
    have hpos := Nat.two_pow_pos height.val
    step*
    all_goals have hp2 := pow_halves ‹1 ≤ _› ‹_ = _ - 1›
    all_goals first
      | ((try simp only [u64_max_val, u64_rmax] at *); scalar_tac)
      | skip

omit law ae in
/-- Peaks inside a range that starts at location 0 have no sibling in its proof. -/
theorem total_siblings_full (peaks : Slice element.Peak) (last : Std.Usize) (s e : Std.U64)
    (hs : s.val = 0) (m : Nat) : ∀ (k : Std.Usize) (x : Nat), peaks.length - k.val = m →
    ValidFrom (peaks.val.drop k.val) x e.val →
    range.total_siblings peaks k last s e ⦃ r => r = some 0#usize ⦄ := by
  induction m with
  | zero =>
    intro k x hm valid
    unfold range.total_siblings
    step*
    all_goals first
      | rfl
      | (exfalso; scalar_tac)
  | succ m ih =>
    intro k x hm valid
    unfold range.total_siblings
    have hsc : ∀ (height : Std.U32) (first : Std.U64), height.val < 64 →
        first.val + 2 ^ height.val ≤ e.val →
        range.sibling_count height first s e ⦃ r => r = 0#usize ⦄ :=
      fun height first b i => sibling_count_full height.val height first s e rfl hs b i
    step*
    case x => exact x + 2 ^ p.height.val
    all_goals
      have hk' : k.val < peaks.length := by scalar_tac
      obtain ⟨hstart, hh64, hmax, hrest⟩ := validFrom_head peaks.val k.val x e.val hk' valid
      have hle := validFrom_le _ _ _ hrest
    · rw [p_post]; exact hh64
    · rw [p_post, hstart]; exact hle
    · rw [show i1.val = k.val + 1 by scalar_tac, p_post]; exact hrest
    subst o_post count_post
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch_some, Std.bind_ok, bind_tc_ok]
    step*
    all_goals first
      | (simp only [Option.some.injEq]; scalar_tac)
      | (exfalso; scalar_tac)

omit law ae in
/-- The first copying loop of `range_list` does nothing when no entry is left to copy. -/
@[local step] theorem range_list_loop0_none (digests : Slice D) (collect : Bool)
    (collected : alloc.vec.Vec (Std.U64 × D)) (peaks : alloc.vec.Vec element.Peak)
    (folded leading listed : Std.Usize) (list : alloc.vec.Vec D) (i : Std.Usize)
    (none : leading.val + listed.val ≤ i.val) :
    range.range_list_loop0 digests collect collected peaks folded leading listed list i ⦃ r =>
      r = (collected, list) ⦄ := by
  unfold range.range_list_loop0
  step
  split
  · exfalso; scalar_tac
  · simp

omit law ae in
/-- The second copying loop of `range_list` does nothing when no entry is left to copy. -/
@[local step] theorem range_list_loop1_none (digests : Slice D) (collect : Bool)
    (collected : alloc.vec.Vec (Std.U64 × D)) (peaks : alloc.vec.Vec element.Peak)
    (last after leading listed : Std.Usize) (list : alloc.vec.Vec D) (j : Std.Usize)
    (none : after.val ≤ j.val) :
    range.range_list_loop1 digests collect collected peaks last after leading listed list j ⦃ r =>
      r = (collected, list) ⦄ := by
  unfold range.range_list_loop1
  split
  · exfalso; scalar_tac
  · simp

omit law ae in
/-- The error of a failed `ok_or` then `?`. -/
theorem ok_or_try_err {α ε : Type _} (o : Option α) (e : ε) (r : core.result.Result α ε)
    (cf : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α)
    (res : core.result.Result Never ε)
    (post : match r with
      | .Ok v => cf = core.ops.control_flow.ControlFlow.Continue v
      | .Err e => cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e))
    (hp : ∀ v, r = .Ok v ↔ o = some v) (h1 : o = none → r = .Err e)
    (h : cf = core.ops.control_flow.ControlFlow.Break res) : res = .Err e := by
  rcases r with v | e'
  · simp_all
  · have hn : o = none := by
      rcases o with _ | w
      · rfl
      · have := (hp w).mpr rfl
        simp at this
    have h2 := h1 hn
    simp only [core.result.Result.Err.injEq] at h2
    subst h2
    simp_all

namespace range_complete

omit law ae in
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

omit law ae in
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

end range_complete

/-- The geometry of the honest structure is valid: its peaks tile its leaves, and `inactive` of them
exist. -/
def Geometry (n : Std.U64) (inactive : Std.Usize) : Prop :=
  ∃ peaks, peaksF law n = some peaks ∧ peaks.length ≤ 64 ∧ ValidFrom peaks.val 0 n.val ∧
    inactive.val ≤ peaks.length

omit law ae in
/-- `range_layout.spec`, and that the layout exists over valid peaks. -/
theorem range_layout.spec_some (peaks : Slice element.Peak) (inactive : Std.Usize)
    (backward : Bool) (s e : Std.U64) :
    range.range_layout peaks inactive backward s e ⦃ o =>
      (∀ n, ValidFrom peaks.val 0 n → s.val < e.val → s.val < n → inactive.val ≤ peaks.length → o ≠ none) ∧
      ∀ l, o = some l →
      l.first.val < l.last.val ∧ l.last.val ≤ peaks.length ∧ inactive.val ≤ peaks.length ∧
      (∀ j (h : j < peaks.length), j < l.first.val → EndsBefore peaks.val[j] s.val) ∧
      (∀ h : l.first.val < peaks.length, ¬EndsBefore peaks.val[l.first.val] s.val) ∧
      (∀ j (h : j < peaks.length), l.first.val ≤ j → j < l.last.val →
        peaks.val[j].start.val < e.val) ∧
      (∀ h : l.last.val < peaks.length, e.val ≤ peaks.val[l.last.val].start.val) ∧
      l.folded.val = (if backward then min inactive.val l.first.val else l.first.val) ∧
      l.listed_after.val = (if backward then min (inactive.val - l.last.val)
        (peaks.length - l.last.val) else peaks.length - l.last.val) ⦄ := by
  obtain ⟨o, ho, hp⟩ := spec_exists (range_layout.spec peaks inactive backward s e)
  rw [ho, Std.WP.spec_ok]
  refine ⟨fun n v hse hsn hI => ?_, hp⟩
  have := range_complete.rh_layout_some peaks inactive backward s e n v hse hsn hI
  rwa [ho, Std.WP.spec_ok] at this

attribute [-step] range_layout.spec in
attribute [local step] range_layout.spec_some in
set_option maxHeartbeats 4000000 in
include law ae in
/-- Over every location of the structure, with no digest, `range_list`, collecting, lists the
honest digests of the peaks, to fold as many as are inactive, and appends every honest node. It
fails only with `InvalidSize`, on an invalid geometry. -/
theorem range_list_full (n : Std.U64) (inactive : Std.Usize) (els : Slice E)
    (digests : Slice D) (collected : alloc.vec.Vec (Std.U64 × D)) (hn : n.val = els.length)
    (pos : 0 < n.val) (hd : digests.length = 0)
    (room : collected.length + 2 * n.val ≤ Usize.max) :
    range.range_list H AE nodes n inactive 0#u64 n els digests true collected ⦃ r =>
      match r.1 with
      | .Ok L => ∃ peaks, peaksF law n = some peaks ∧ peaks.length ≤ 64 ∧
          ValidFrom peaks.val 0 n.val ∧
          L.list.val = peaks.val.map (peakDigestN law (elemOf ae els.val)) ∧
          L.to_fold = inactive ∧
          r.2.val = collected.val ++ peakBelowN law (elemOf ae els.val) peaks.val
      | .Err e => e = .InvalidSize ∧ ¬ Geometry law n inactive ⦄ := by
  unfold range.range_list
  have htot : ∀ (peaks : Slice element.Peak) (k last : Std.Usize) (e : Std.U64) (x : Nat),
      ValidFrom (peaks.val.drop k.val) x e.val →
      range.total_siblings peaks k last 0#u64 e ⦃ r => r = some 0#usize ⦄ :=
    fun peaks k last e x v => total_siblings_full peaks last 0#u64 e rfl _ k x rfl v
  step*
  · -- More than 64 peaks.
    rintro ⟨ps, h1, h2, -⟩
    rw [← o_post, (r_post _).mp (try_cont r cf _ cf_post ‹_›), Option.some.injEq] at h1
    subst h1; scalar_tac
  rename' val => peaks, val1 => layout
  have hvalid : ValidFrom peaks.val 0 n.val := by simpa [deref_val] using b_post.mp ‹b = true›
  have hend : «end».val = n.val := by omega
  have hplen : peaks.deref.length = peaks.val.length := by simp [Slice.length, deref_val]
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9⟩ :=
    o1_post1 layout ((r1_post _).mp (try_cont r1 cf1 _ cf1_post ‹_›))
  simp only [hplen, deref_val] at hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9
  have hfirst : layout.first.val = 0 := by
    by_contra hne
    have h0 : 0 < peaks.val.length := by omega
    have := hl4 0 h0 (by omega)
    have := Nat.two_pow_pos peaks.val[0].height.val
    simp only [EndsBefore] at *
    omega
  have hlast : layout.last.val = peaks.val.length := by
    by_contra hne
    have hlt : layout.last.val < peaks.val.length := by omega
    have h1 := hl7 hlt
    have h2 := validFrom_get peaks.val 0 n.val hvalid layout.last.val hlt
    have := Nat.two_pow_pos peaks.val[layout.last.val].height.val
    omega
  have hfolded : layout.folded.val = 0 := by rw [hl8, hfirst]; split <;> omega
  have hla : layout.listed_after.val = 0 := by rw [hl9, hlast]; split <;> omega
  obtain ⟨first, last, folded, listed_after⟩ := layout
  simp only at hfirst hlast hfolded hla ⊢
  obtain rfl : first = 0#usize := by scalar_tac
  obtain rfl : folded = 0#usize := by scalar_tac
  obtain rfl : listed_after = 0#usize := by scalar_tac
  simp only [gt_iff_lt, lt_self_iff_false, ↓reduceIte, bind_tc_ok]
  step*
  split
  · exfalso; scalar_tac
  step*
  case x => exact 0
  case a => rw [hend]; simpa [deref_val] using hvalid
  subst o2_post
  simp only [core.option.Option.ok_or_some, Std.bind_ok, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  step*
  case x => exact 0
  case n => exact n.val
  case full => exact ⟨rfl, by simp only; omega⟩
  case valid => simpa [deref_val] using hvalid
  case inside => simp only; omega
  case room => rw [collected1_post]; simpa using room
  subst r3_post
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, bind_tc_ok,
    show ¬(0#usize = 1#usize) by decide, ↓reduceIte]
  step*
  refine ⟨peaks, by rw [← o_post]; exact (r_post _).mp (try_cont r cf _ cf_post ‹_›),
    by have := ‹¬peaks.len > 64#usize›; scalar_tac, hvalid, ?_, ?_, ?_⟩
  · subst_vars
    simpa [deref_val, alloc.vec.Vec.new] using r3_post2
  · apply UScalar.eq_of_val_eq
    simpa [foldCountN] using i13_post
  · subst_vars
    simpa [deref_val] using r3_post1
  · -- No layout.
    have hn1 : o1 = none := by
      rcases o1 with _ | w
      · rfl
      · have := (r1_post w).mpr rfl
        simp_all
    have hres := ok_or_try_err o1 _ r1 cf1 _ cf1_post r1_post r1_post1 ‹_›
    subst r3_post
    refine ⟨by simp_all, ?_⟩
    rintro ⟨ps, h1, -, h3, h4⟩
    rw [← o_post, (r_post _).mp (try_cont r cf _ cf_post ‹_›), Option.some.injEq] at h1
    subst h1
    exact o1_post n.val (by simpa [deref_val] using h3) (by simp only [end_post]; omega) pos
      (by simpa [Slice.length, deref_val] using h4) hn1
  · -- The peaks do not tile the leaves.
    rintro ⟨ps, h1, -, h3, -⟩
    rw [← o_post, (r_post _).mp (try_cont r cf _ cf_post ‹_›), Option.some.injEq] at h1
    subst h1; exact ‹¬b = true› (b_post.mpr (by simpa [deref_val] using h3))
  · -- No peaks.
    have hn1 : o = none := by
      rcases o with _ | w
      · rfl
      · have := (r_post w).mpr rfl
        simp_all
    have hres := ok_or_try_err o _ r cf _ cf_post r_post r_post1 ‹_›
    subst r3_post
    refine ⟨by simp_all, ?_⟩
    rintro ⟨ps, h1, -⟩
    rw [← o_post, hn1] at h1; simp at h1

omit ae in
/-- `fold_peaks` of a nonempty list folds as many entries as it has or fewer. -/
theorem foldPeaksN_ne_none (l : List D) (toFold : Nat) (hne : l ≠ []) (hle : toFold ≤ l.length) :
    foldPeaksN law l toFold ≠ none := by
  have hpos := List.length_pos_iff.mpr hne
  have some_of : ∀ (m i e : Nat) (acc : D), e - i = m → e ≤ l.length → foldFromN law l acc i e ≠ none := by
    intro m
    induction m with
    | zero => intro i e acc h1 _; unfold foldFromN; rw [if_pos (by omega)]; simp
    | succ m ih =>
      intro i e acc h1 h2
      unfold foldFromN
      rw [if_neg (by omega), dif_pos (by omega)]
      exact ih _ _ _ (by omega) h2
  unfold foldPeaksN
  rw [dif_neg hne]
  simp only
  rw [if_neg (by split <;> omega)]
  split
  · split
    · rename_i h; exact absurd h (some_of _ _ _ _ rfl (by split <;> omega))
    · split <;> split <;> simp
  · exact some_of _ _ _ _ rfl (le_refl _)

/-- The fold and commitment of the honest peak digests: the honest root. -/
noncomputable def honestRootN (el : Nat → Slice Std.U8) (n : Std.U64) (inactive : Std.Usize)
    (peaks : List element.Peak) : Option D :=
  (foldPeaksN law (peaks.map (peakDigestN law el)) inactive.val).map (commitF law n inactive)

set_option maxHeartbeats 1000000 in
include law ae in
/-- Over every location of the structure, with no digest, `range_root`, collecting, returns the
honest root and appends every honest node. It fails only on an invalid geometry. -/
theorem range_root_full (n : Std.U64) (inactive : Std.Usize) (els : Slice E)
    (digests : Slice D) (collected : alloc.vec.Vec (Std.U64 × D)) (hn : n.val = els.length)
    (pos : 0 < n.val) (hd : digests.length = 0)
    (room : collected.length + 2 * n.val ≤ Usize.max) :
    range.range_root H AE nodes n inactive 0#u64 n els digests true collected ⦃ r =>
      match r.1 with
      | .Ok root => ∃ peaks, peaksF law n = some peaks ∧ peaks.length ≤ 64 ∧
          ValidFrom peaks.val 0 n.val ∧
          honestRootN law (elemOf ae els.val) n inactive peaks.val = some root ∧
          r.2.val = collected.val ++ peakBelowN law (elemOf ae els.val) peaks.val
      | .Err _ => ¬ Geometry law n inactive ⦄ := by
  unfold range.range_root
  step with range_list_full law ae n inactive els digests collected hn pos hd room
    as ⟨ r, collected1, hr ⟩
  cases r with
  | Err e =>
    simp only at hr ⊢
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using hr.2
  | Ok listed =>
    simp only at hr ⊢
    obtain ⟨peaks, hpk, hsmall, hvalid, hlist, hfold, hcol⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, bind_tc_ok]
    step*
    rcases r1 with v | e
    · have hv : o = some v := (r1_post v).mp rfl
      simp only [Std.bind_ok, bind_tc_ok]
      step*
      refine ⟨peaks, hpk, hsmall, hvalid, ?_, hcol⟩
      simp only [honestRootN]
      rw [← hlist, ← hfold, ← deref_val, ← o_post, hv]
      simp [t_post, hfold]
    · have ho : o = none := by
        rcases o with _ | w
        · rfl
        · have := (r1_post w).mpr rfl
          simp at this
      have h2 := r1_post1 ho
      simp only [core.result.Result.Err.injEq] at h2
      subst h2
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      rintro ⟨ps, h1, -, -, h4⟩
      obtain rfl := Option.some.inj (hpk.symm.trans h1)
      exact foldPeaksN_ne_none law _ _ (by rw [deref_val, hlist]; simp; intro h; rw [h] at hvalid
                                           simp only [ValidFrom] at hvalid; omega)
        (by rw [deref_val, hlist, hfold]; simpa using h4) (o_post.symm.trans ho)

end commonware_storage.merkle.formal
