module

public import CommonwareStorage.Qmdb.IndexValues

/-! # The cursor side of the chain interface

Proves `visit_spec`, `updated_spec`, `inserted_spec` and `deleted_spec`, in terms of the models of
`IndexModel.lean`, about production's `storage::Cursor`: `next_at` is one step of the cursor, the
loops of the harness repeat it, and `drop_spec` is what dropping the cursor writes back. Checked;
nothing here is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace commonware_storage.index.formal
open claims.terms environment.harness

/-- The harness's index entry. -/
local notation "SI" =>
  environment.harness.Slot.Insts.Commonware_storageIndexStorageIndexEntryU64U64
abbrev Cur (S : Type) := storage.Cursor Std.U64 Std.U64 Slot S

/-- The operations of production's cursor on the harness's entry. -/
local notation "cnext" => storage.Cursor.Insts.Commonware_storageIndexCursor.next
  U64.Insts.CoreHashHash core.cmp.EqU64 core.marker.CopyU64 SI
local notation "cupdate" => storage.Cursor.Insts.Commonware_storageIndexCursor.update
  U64.Insts.CoreHashHash core.cmp.EqU64 core.marker.CopyU64 SI
local notation "cinsert" => storage.Cursor.Insts.Commonware_storageIndexCursor.insert
  U64.Insts.CoreHashHash core.cmp.EqU64 core.marker.CopyU64 SI

local notation "cdelete" => storage.Cursor.Insts.Commonware_storageIndexCursor.delete
  U64.Insts.CoreHashHash core.cmp.EqU64 core.marker.CopyU64 SI

variable {S H : Type} (BI : core.hash.BuildHasher S H) (ext : Externals)

/-- What the borrow of the overflow map gives back through a cursor. -/
def giveBack (cur : Cur S) : Cur S → Cur S := fun x => { cur with overflow := x.overflow }

theorem giveBack_eq (cur : Cur S) :
    giveBack cur = fun x => { cur with overflow := x.overflow } := rfl

@[simp] theorem giveBack_overflow (cur x : Cur S) : (giveBack cur x).overflow = x.overflow := rfl

section
variable (key head : Std.U64) (c : alloc.vec.Vec Std.U64) (h : S)

/-- The cursor `cur` has returned the first `k` values of the chain. -/
def At (cur : Cur S) (k : Nat) : Prop :=
  cur.entry = some ⟨key, head⟩ ∧
  ((k = 0 ∧ cur.state = .NeedNext none ∧ cur.chain = none ∧ cur.overflow = ovm key c h) ∨
   (k = 1 ∧ cur.state = .Active .Head ∧ cur.chain = none ∧ cur.overflow = ovm key c h) ∨
   ∃ i : Std.Usize, 2 ≤ k ∧ i.val + k = c.val.length + 1 ∧ cur.state = .Active (.Overflow i) ∧
     cur.chain = some c ∧ cur.overflow = ovmNil h)

/-- The cursor `cur` has returned `None`. -/
def End (cur : Cur S) : Prop :=
  cur.entry = some ⟨key, head⟩ ∧ cur.state = .Done ∧ cur.chain = some c ∧ cur.overflow = ovmNil h

/-- The cursor `cur` holds the inline value `head` and the overflow values `c`, in the map or
taken from it, and keeps its entry. -/
def Holds (cur : Cur S) : Prop :=
  cur.entry = some ⟨key, head⟩ ∧ cur.state ≠ .EntryRemoved ∧
  ((cur.chain = none ∧ cur.overflow = ovm key c h) ∨
   (cur.chain = some c ∧ cur.overflow = ovmNil h))

variable {key head c h}

theorem At.holds {cur : Cur S} {k : Nat} (ha : At key head c h cur k) :
    Holds key head c h cur := by
  obtain ⟨he, ⟨-, hs, hc, ho⟩ | ⟨-, hs, hc, ho⟩ | ⟨i, -, -, hs, hc, ho⟩⟩ := ha <;>
    simp [Holds, he, hs, hc, ho]

theorem End.holds {cur : Cur S} (ha : End key head c h cur) : Holds key head c h cur := by
  obtain ⟨he, hs, hc, ho⟩ := ha
  simp [Holds, he, hs, hc, ho]

/-- The first use of the chain takes it from the overflow map; later ones keep it. -/
theorem chain_mut_eq {cur : Cur S} (hh : Holds key head c h cur) :
    storage.Cursor.chain_mut U64.Insts.CoreHashHash core.cmp.EqU64 core.marker.CopyU64 SI BI cur =
      ok (c, fun v => { cur with overflow := ovmNil h, chain := some v }, giveBack cur) := by
  obtain ⟨en, ov, ch, st, k1, k2, k3⟩ := cur
  obtain ⟨he, -, ⟨hc, ho⟩ | ⟨hc, ho⟩⟩ := hh <;> simp only at he hc ho <;> subst he hc ho <;>
    unfold storage.Cursor.chain_mut
  · by_cases hn : c.val = []
    · obtain rfl := vec_nil hn
      simp [core.option.Option.unwrap, Slot.Insts.Commonware_storageIndexStorageIndexEntryU64U64.key,
        ovm_nil, std.collections.hash.map.HashMap.is_empty, ovmNil, core.core.mem.forget, giveBack_eq,
        core.option.Option.as_mut]
    · have hemp : std.collections.hash.map.HashMap.is_empty (ovm key c h) = ok false := by
        simp [std.collections.hash.map.HashMap.is_empty, ovm, hn]
      simp [core.option.Option.unwrap, Slot.Insts.Commonware_storageIndexStorageIndexEntryU64U64.key,
        hemp, remove_ovm BI key c h hn, giveBack_eq, core.option.Option.unwrap_or_default, core.core.mem.forget,
        core.option.Option.as_mut]
  · simp [core.option.Option.unwrap, Slot.Insts.Commonware_storageIndexStorageIndexEntryU64U64.key,
      core.option.Option.as_mut, giveBack_eq]

theorem usize_sub_one (x : Std.Usize) (hx : 0 < x.val) :
    ∃ i : Std.Usize, x - 1#usize = ok i ∧ i.val = x.val - 1 :=
  LawfulCheck.exists_of_spec (by step*)

/-- One step of the cursor: the next value of the chain, or `None` after the last. -/
theorem next_at {cur : Cur S} {k : Nat} (ha : At key head c h cur k) (hk : k ≤ c.val.length + 1) :
    ∃ cur', cnext BI cur = ok ((orderM head c.val)[k]?, cur', giveBack cur) ∧
      if k ≤ c.val.length then At key head c h cur' (k + 1) else End key head c h cur' := by
  have hh := ha.holds
  obtain ⟨he, ⟨rfl, hs, hc, ho⟩ | ⟨rfl, hs, hc, ho⟩ | ⟨i, h2, hi, hs, hc, ho⟩⟩ := ha
  · refine ⟨{ cur with state := .Active .Head }, ?_, by simp [At, he, hc, ho]⟩
    obtain ⟨en, ov, ch, st, k1, k2, k3⟩ := cur
    simp only at he hs; subst he hs
    simp [storage.Cursor.Insts.Commonware_storageIndexCursor.next, storage.Cursor.head_mut,
      core.option.Option.as_mut,
      Slot.Insts.Commonware_storageIndexStorageIndexEntryU64U64.get_mut, orderM, giveBack_eq]
  · have hm := chain_mut_eq BI hh
    unfold storage.Cursor.Insts.Commonware_storageIndexCursor.next
    rw [hs]
    simp only [hm, bind_tc_eq, bind_ok, uncurry_apply_pair]
    rcases hn : c.val.length with _ | n
    · have hlen : (alloc.vec.Vec.len c).val = 0 := by simpa using hn
      have hnil : c.val = [] := List.eq_nil_of_length_eq_zero hn
      refine ⟨{ cur with overflow := ovmNil h, chain := some c, state := .Done }, ?_, ?_⟩
      · simp [hnil, hlen, orderM, giveBack_eq, hs]
      · exact ⟨he, rfl, rfl, rfl⟩
    · have hlen : (alloc.vec.Vec.len c).val = n + 1 := by simpa using hn
      have hlt : n < c.val.length := by omega
      obtain ⟨i, hi, hiv⟩ := usize_sub_one (alloc.vec.Vec.len c) (by omega)
      have hiv' : i.val = n := by omega
      have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) c i =
          ok (c.val[n]) := by
        simp [alloc.vec.Vec.index_usize, hiv', List.getElem?_eq_getElem hlt]
      have hr : (orderM head c.val)[1]? = some (c.val[n]) := by
        rw [orderM, List.getElem?_cons_succ, List.getElem?_reverse (by omega),
          ← List.getElem?_eq_getElem hlt]
        congr 1; omega
      refine ⟨{ cur with overflow := ovmNil h, chain := some c,
                         state := .Active (.Overflow i) }, ?_, ?_⟩
      · simp only [hlen, hi, bind_tc_eq, bind_ok, uncurry_apply_pair, core.option.Option.as_ref, core.option.Option.unwrap,
          ofOption, hix, hr, giveBack_eq, hs]
      · rw [if_pos (by omega)]
        exact ⟨he, Or.inr (Or.inr ⟨i, by omega, by omega, rfl, rfl, rfl⟩)⟩
  · unfold storage.Cursor.Insts.Commonware_storageIndexCursor.next
    rw [hs]
    rcases h0 : i.val with _ | n
    · refine ⟨{ cur with state := .Done }, ?_, ?_⟩
      · rw [List.getElem?_eq_none (by simp; omega)]
        simp only [h0, giveBack_eq, hs]
      · rw [if_neg (by omega)]
        exact ⟨he, rfl, hc, ho⟩
    · obtain ⟨i1, hi1, hiv⟩ := usize_sub_one i (by omega)
      have hiv' : i1.val = n := by omega
      have hlt : n < c.val.length := by omega
      have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) c i1 =
          ok (c.val[n]) := by
        simp [alloc.vec.Vec.index_usize, hiv', List.getElem?_eq_getElem hlt]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hr : (orderM head c.val)[m + 1]? = some (c.val[n]) := by
        rw [orderM, List.getElem?_cons_succ, List.getElem?_reverse (by omega),
          ← List.getElem?_eq_getElem hlt]
        congr 1; omega
      refine ⟨{ cur with state := .Active (.Overflow i1) }, ?_, ?_⟩
      · simp only [h0, hi1, bind_tc_eq, bind_ok, uncurry_apply_pair, hc, core.option.Option.as_ref, core.option.Option.unwrap,
          ofOption, hix, hr, giveBack_eq, hs]
      · rw [if_pos (by omega)]
        exact ⟨he, Or.inr (Or.inr ⟨i1, by omega, by omega, rfl, hc, ho⟩)⟩

/-- The rest of a walk: `d` values are left. -/
theorem visit_at (d : Nat) (back : Cur S → OMap S) (seen : alloc.vec.Vec Std.U64) (cur : Cur S)
    (k : Nat) (ha : At key head c h cur k) (hd : k + d = c.val.length + 1)
    (hs : seen.val = (orderM head c.val).take k) (fits : c.val.length + 2 ≤ Usize.max) :
    visit_loop BI ext back seen cur ⦃ r => r.1.val = orderM head c.val ∧
      End key head c h r.2 ⦄ := by
  induction d generalizing back seen cur k with
  | zero =>
    obtain ⟨cur', h1, h2⟩ := next_at BI ha (by omega)
    rw [if_neg (by omega)] at h2
    rw [List.getElem?_eq_none (by simp; omega)] at h1
    rw [visit_loop, h1]
    simp only [bind_tc_eq, bind_ok, uncurry_apply_pair, Std.WP.spec_ok]
    exact ⟨by rw [hs, List.take_of_length_le (by simp; omega)], h2⟩
  | succ d ih =>
    obtain ⟨cur', h1, h2⟩ := next_at BI ha (by omega)
    rw [if_pos (by omega)] at h2
    have hk : k < (orderM head c.val).length := by simp; omega
    rw [List.getElem?_eq_getElem hk] at h1
    rw [visit_loop, h1]
    simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
    have hl : seen.val.length < Usize.max := by rw [hs]; simp; omega
    step as ⟨seen1, seen1_post⟩
    exact ih _ seen1 cur' (k + 1) h2 (by omega) (by
      rw [seen1_post, hs, List.take_add_one, List.getElem?_eq_getElem hk]; rfl)

/-- The insert's steps: the cursor is on the `steps`-th value, or past the last. -/
theorem inserted_at (d : Nat) (back : Cur S → OMap S) (steps stepped : Std.Usize) (cur : Cur S)
    (hb : ∀ x, back x = x.overflow) (ha : At key head c h cur stepped.val)
    (hd : stepped.val + d = steps.val) (hle : stepped.val ≤ c.val.length + 1) :
    inserted_loop BI ext back steps cur stepped ⦃ r =>
      (let cur' : Cur S := ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1⟩
       (steps.val ≤ c.val.length + 1 ∧ At key head c h cur' steps.val) ∨
         (c.val.length + 1 < steps.val ∧ End key head c h cur')) ∧
      ∀ x, r.2.2.2.2.2.2.2 x = x ⦄ := by
  induction d generalizing back cur stepped with
  | zero =>
    have hge : ¬ stepped < steps := by scalar_tac
    have e : stepped.val = steps.val := by omega
    rw [inserted_loop, if_neg hge]
    simp only [Std.WP.spec_ok]
    exact ⟨Or.inl ⟨by omega, by rw [← e]; exact ha⟩, fun x => by rw [hb]⟩
  | succ d ih =>
    have hlt : stepped < steps := by scalar_tac
    obtain ⟨cur', h1, h2⟩ := next_at BI ha hle
    rw [inserted_loop, if_pos hlt, h1]
    by_cases hk : stepped.val ≤ c.val.length
    · rw [if_pos hk] at h2
      rw [List.getElem?_eq_getElem (by simp; omega)]
      simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
      step as ⟨stepped1, stepped1_post⟩
      exact ih _ stepped1 cur' (fun x => by rw [hb]; rfl) (by rw [stepped1_post]; exact h2)
        (by omega) (by omega)
    · rw [if_neg hk] at h2
      rw [List.getElem?_eq_none (by simp; omega)]
      simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
      rw [inserted_loop, if_neg (by scalar_tac)]
      simp only [Std.WP.spec_ok]
      exact ⟨Or.inr ⟨by omega, h2⟩, fun x => by rw [hb]; rfl⟩

theorem updated_at (d : Nat) (back : Cur S → OMap S) (steps stepped : Std.Usize) (cur : Cur S)
    (hb : ∀ x, back x = x.overflow) (ha : At key head c h cur stepped.val)
    (hd : stepped.val + d = steps.val) (hle : steps.val ≤ c.val.length + 1) :
    updated_loop BI ext back steps cur stepped ⦃ r =>
      At key head c h ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1⟩
        steps.val ∧ ∀ x, r.2.2.2.2.2.2.2 x = x ⦄ := by
  induction d generalizing back cur stepped with
  | zero =>
    have hge : ¬ stepped < steps := by scalar_tac
    have e : stepped.val = steps.val := by omega
    rw [updated_loop, if_neg hge]
    simp only [Std.WP.spec_ok]
    exact ⟨by rw [← e]; exact ha, fun x => by rw [hb]⟩
  | succ d ih =>
    have hlt : stepped < steps := by scalar_tac
    obtain ⟨cur', h1, h2⟩ := next_at BI ha (by omega)
    rw [if_pos (by omega)] at h2
    have hk : stepped.val < (orderM head c.val).length := by simp; omega
    rw [List.getElem?_eq_getElem hk] at h1
    rw [updated_loop, if_pos hlt, h1]
    simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
    step as ⟨stepped1, stepped1_post⟩
    exact ih _ stepped1 cur' (fun x => by rw [hb]; rfl) (by rw [stepped1_post]; exact h2) (by omega)

theorem deleted_at (d : Nat) (back : Cur S → OMap S) (steps stepped : Std.Usize) (cur : Cur S)
    (hb : ∀ x, back x = x.overflow) (ha : At key head c h cur stepped.val)
    (hd : stepped.val + d = steps.val) (hle : steps.val ≤ c.val.length + 1) :
    deleted_loop BI ext back steps cur stepped ⦃ r =>
      At key head c h ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1⟩
        steps.val ∧ ∀ x, r.2.2.2.2.2.2.2 x = x ⦄ := by
  induction d generalizing back cur stepped with
  | zero =>
    have hge : ¬ stepped < steps := by scalar_tac
    have e : stepped.val = steps.val := by omega
    rw [deleted_loop, if_neg hge]
    simp only [Std.WP.spec_ok]
    exact ⟨by rw [← e]; exact ha, fun x => by rw [hb]⟩
  | succ d ih =>
    have hlt : stepped < steps := by scalar_tac
    obtain ⟨cur', h1, h2⟩ := next_at BI ha (by omega)
    rw [if_pos (by omega)] at h2
    have hk : stepped.val < (orderM head c.val).length := by simp; omega
    rw [List.getElem?_eq_getElem hk] at h1
    rw [deleted_loop, if_pos hlt, h1]
    simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
    step as ⟨stepped1, stepped1_post⟩
    exact ih _ stepped1 cur' (fun x => by rw [hb]; rfl) (by rw [stepped1_post]; exact h2) (by omega)

/-- Dropping a cursor writes its overflow values back. -/
theorem drop_spec {cur : Cur S} (hh : Holds key head c h cur) :
    storage.Cursor.drop_glue U64.Insts.CoreHashHash core.cmp.EqU64 core.marker.CopyU64 SI BI ext cur
      ⦃ r => r.1.overflow = ovm key c h ∧ ∀ x, (r.2 x).overflow = x.overflow ⦄ := by
  obtain ⟨en, ov, ch, st, k1, k2, k3⟩ := cur
  obtain ⟨he, hs, hc⟩ := hh
  simp only at he hs hc
  subst he
  unfold storage.Cursor.drop_glue storage.Cursor.Insts.CoreOpsDropDrop.drop
  have hi : alloc.vec.Vec.is_empty c = ok (decide (c.val = [])) := by
    simp [alloc.vec.Vec.is_empty, List.isEmpty_iff, Bool.eq_iff_iff]
  rcases hc with ⟨hc, ho⟩ | ⟨hc, ho⟩ <;> subst hc ho
  · cases st <;> first | exact absurd rfl hs | simp [core.option.Option.take]
  · by_cases hn : c.val = []
    · cases st <;> first
        | exact absurd rfl hs
        | simp [core.option.Option.take, hi, hn, ovm_nil hn]
    · cases st <;> first
        | exact absurd rfl hs
        | simp [core.option.Option.take, hi, hn, core.option.Option.unwrap,
            Slot.Insts.Commonware_storageIndexStorageIndexEntryU64U64.key,
            insert_nil BI key c h hn]

/-- A cursor that keeps its entry leaves the inline value it holds. -/
theorem left_eq {cur : Cur S} (hh : Holds key head c h cur) :
    storage.Cursor.removes_entry U64.Insts.CoreHashHash core.cmp.EqU64 core.marker.CopyU64 SI BI cur
      = ok false ∧ cur.entry = some ⟨key, head⟩ := by
  refine ⟨?_, hh.1⟩
  have := hh.2.1
  unfold storage.Cursor.removes_entry storage.State.removes_entry
  cases h : cur.state <;> simp_all

theorem rev_set {α : Type} (l : List α) (j : Nat) (hj : j < l.length) (v : α) :
    (l.set j v).reverse = l.reverse.set (l.length - 1 - j) v := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.length_set, List.length_reverse] at h1 h2
    simp only [List.getElem_reverse, List.getElem_set, List.length_set, List.length_reverse]
    split <;> split <;> first | rfl | omega

/-- An update replaces the value the cursor returned last. -/
theorem cupdate_at {cur : Cur S} {k : Nat} (ha : At key head c h cur k) (h1 : 1 ≤ k)
    (new : Std.U64) :
    ∃ cur' head' c', cupdate BI cur new = ok (cur', giveBack cur) ∧
      Holds key head' c' h cur' ∧
      orderM head' c'.val = (orderM head c.val).set (k - 1) new := by
  unfold storage.Cursor.Insts.Commonware_storageIndexCursor.update
  obtain ⟨he, ⟨rfl, -⟩ | ⟨rfl, hs, hc, ho⟩ | ⟨i, h2, hi, hs, hc, ho⟩⟩ := ha
  · omega
  · refine ⟨{ cur with entry := some ⟨key, new⟩ }, new, c, ?_, ?_, by simp [orderM]⟩
    · simp [hs, storage.Cursor.head_mut, he, core.option.Option.as_mut, giveBack_eq,
        Slot.Insts.Commonware_storageIndexStorageIndexEntryU64U64.get_mut]
    · simp [Holds, hs, hc, ho]
  · have hlt : i.val < c.val.length := by omega
    obtain ⟨⟨x, b⟩, hm, -, hb⟩ := LawfulCheck.exists_of_spec
      (alloc.vec.Vec.index_mut_usize_spec c i (by simpa using hlt))
    refine ⟨{ cur with chain := some (b new) }, head, b new, ?_, ?_, ?_⟩
    · simp [hs, hc, core.option.Option.as_mut, hm, giveBack_eq]
    · simp [Holds, he, hs, ho]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      simp [hb, orderM, rev_set _ _ hlt]
      congr 1; omega

theorem rev_insertIdx {α : Type} (l : List α) (i : Nat) (hi : i ≤ l.length) (v : α) :
    (l.insertIdx i v).reverse = l.reverse.insertIdx (l.length - i) v := by
  have hlen : (l.insertIdx i v).length = l.length + 1 := by rw [List.length_insertIdx, if_pos hi]
  apply List.ext_getElem
  · simp [List.length_insertIdx, hi]
  · intro n h1 h2
    have h1' : n < l.length + 1 := by simpa [hlen] using h1
    simp only [List.getElem_reverse, List.getElem_insertIdx, hlen]
    split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- Inserting among the overflow values, in the order of iteration. -/
theorem orderM_insertIdx (head : Std.U64) (l : List Std.U64) (i : Nat) (hi : i ≤ l.length)
    (v : Std.U64) :
    orderM head (l.insertIdx i v) = (orderM head l).insertIdx (l.length - i + 1) v := by
  simp [orderM, rev_insertIdx l i hi]

/-- An insert goes right after the value the cursor returned last. -/
theorem cinsert_at (hde : ∀ r, ∃ g, ext.telemetry_metrics_DerefRegisteredM_deref_0 r = ok g)
    (hinc : ∀ g, ∃ v, ext.metrics_gauge_Gauge_inc g = ok v) {cur : Cur S} {k : Nat}
    (ha : At key head c h cur k) (h1 : 1 ≤ k) (new : Std.U64)
    (fits : c.val.length + 1 ≤ Usize.max) :
    ∃ cur' c', cinsert BI ext cur new = ok (cur', giveBack cur) ∧
      Holds key head c' h cur' ∧ orderM head c'.val = (orderM head c.val).insertIdx k new := by
  have hm := chain_mut_eq BI ha.holds
  obtain ⟨g, hg⟩ := hde cur.items
  obtain ⟨u, hu⟩ := hinc g
  obtain ⟨he, ⟨rfl, -⟩ | ⟨rfl, hs, -, -⟩ | ⟨i, h2, hi, hs, -, -⟩⟩ := ha
  · omega
  · obtain ⟨c', hc', hv⟩ := LawfulCheck.exists_of_spec
      (alloc.vec.Vec.insert_spec c (alloc.vec.Vec.len c) new (by simp) (by simpa using fits))
    refine ⟨{ cur with overflow := ovmNil h, chain := some c',
                       state := .NeedNext (some (.Overflow (alloc.vec.Vec.len c))) }, c', ?_, ?_, ?_⟩
    · unfold storage.Cursor.Insts.Commonware_storageIndexCursor.insert
      simp [hs, hg, hu, hm, hc', giveBack_eq]
    · simp [Holds, he]
    · rw [hv, orderM_insertIdx _ _ _ (by simp)]; simp
  · obtain ⟨c', hc', hv⟩ := LawfulCheck.exists_of_spec
      (alloc.vec.Vec.insert_spec c i new (by simp; omega) (by simpa using fits))
    refine ⟨{ cur with overflow := ovmNil h, chain := some c',
                       state := .NeedNext (some (.Overflow i)) }, c', ?_, ?_, ?_⟩
    · unfold storage.Cursor.Insts.Commonware_storageIndexCursor.insert
      simp [hs, hg, hu, hm, hc', giveBack_eq]
    · simp [Holds, he]
    · rw [hv, orderM_insertIdx _ _ _ (by omega)]
      congr 1; omega

/-- An insert after the last value appends. -/
theorem cinsert_end (hde : ∀ r, ∃ g, ext.telemetry_metrics_DerefRegisteredM_deref_0 r = ok g)
    (hinc : ∀ g, ∃ v, ext.metrics_gauge_Gauge_inc g = ok v) {cur : Cur S}
    (ha : End key head c h cur) (new : Std.U64) (fits : c.val.length + 1 ≤ Usize.max) :
    ∃ cur' c', cinsert BI ext cur new = ok (cur', giveBack cur) ∧
      Holds key head c' h cur' ∧
      orderM head c'.val = (orderM head c.val).insertIdx (c.val.length + 1) new := by
  have hm := chain_mut_eq BI ha.holds
  obtain ⟨g, hg⟩ := hde cur.items
  obtain ⟨u, hu⟩ := hinc g
  obtain ⟨c', hc', hv⟩ := LawfulCheck.exists_of_spec
    (alloc.vec.Vec.insert_spec c 0#usize new (by simp) (by simpa using fits))
  refine ⟨{ cur with overflow := ovmNil h, chain := some c' }, c', ?_, ?_, by
    rw [hv, orderM_insertIdx _ _ _ (by simp)]; simp⟩
  · unfold storage.Cursor.Insts.Commonware_storageIndexCursor.insert
    simp [ha.2.1, hg, hu, hm, hc', giveBack_eq]
  · simp [Holds, ha.1, ha.2.1]

theorem rev_eraseIdx {α : Type} (l : List α) (i : Nat) (hi : i < l.length) :
    (l.eraseIdx i).reverse = l.reverse.eraseIdx (l.length - 1 - i) := by
  have hlen : (l.eraseIdx i).length = l.length - 1 := List.length_eraseIdx_of_lt hi
  apply List.ext_getElem
  · rw [List.length_reverse, hlen, List.length_eraseIdx_of_lt (by simp; omega), List.length_reverse]
  · intro n h1 h2
    have h1' : n < l.length - 1 := by simpa [hlen] using h1
    simp only [List.getElem_reverse, List.getElem_eraseIdx, hlen]
    split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- A delete removes the value the cursor returned last, or the entry with its only value. -/
theorem cdelete_at (hde : ∀ r, ∃ g, ext.telemetry_metrics_DerefRegisteredM_deref_0 r = ok g)
    (hdc : ∀ r, ∃ g, ext.telemetry_metrics_DerefRegisteredM_deref_1 r = ok g)
    (hdec : ∀ g, ∃ v, ext.metrics_gauge_Gauge_dec g = ok v)
    (hinc : ∀ g, ∃ v, ext.metrics_counter_Counter_inc g = ok v) {cur : Cur S} {k : Nat}
    (ha : At key head c h cur k) (h1 : 1 ≤ k) :
    ∃ cur', cdelete BI ext cur = ok (cur', giveBack cur) ∧
      ((c.val = [] ∧ cur'.state = .EntryRemoved ∧ cur'.entry = some ⟨key, head⟩) ∨
       ∃ head' c', Holds key head' c' h cur' ∧
         orderM head' c'.val = (orderM head c.val).eraseIdx (k - 1)) := by
  have hm := chain_mut_eq BI ha.holds
  obtain ⟨p, hp⟩ := hdc cur.pruned
  obtain ⟨w, hw⟩ := hinc p
  obtain ⟨g, hg⟩ := hde cur.items
  obtain ⟨u, hu⟩ := hdec g
  obtain ⟨he, ⟨rfl, -⟩ | ⟨rfl, hs, -, -⟩ | ⟨i, h2, hi, hs, hc, ho⟩⟩ := ha
  · omega
  · obtain ⟨⟨x, c'⟩, hpop, hx, hv, -, hcase⟩ := LawfulCheck.exists_of_spec (alloc.vec.Vec.pop.spec c)
    cases x with
    | none =>
      refine ⟨{ cur with overflow := ovmNil h, chain := some c', state := .EntryRemoved }, ?_,
        Or.inl ⟨by simpa using hcase, rfl, he⟩⟩
      unfold storage.Cursor.Insts.Commonware_storageIndexCursor.delete
      simp [hs, hp, hw, hg, hu, hm, hpop, giveBack_eq]
    | some a =>
      refine ⟨{ cur with entry := some ⟨key, a⟩, overflow := ovmNil h, chain := some c',
                         state := .NeedNext none }, ?_, Or.inr ⟨a, c', by simp [Holds], ?_⟩⟩
      · unfold storage.Cursor.Insts.Commonware_storageIndexCursor.delete
        simp [hs, hp, hw, hg, hu, hm, hpop, giveBack_eq, storage.Cursor.head_mut, he,
          core.option.Option.as_mut,
          Slot.Insts.Commonware_storageIndexStorageIndexEntryU64U64.get_mut]
      · simp only at hcase
        simp [orderM, ← hcase]
  · have hlt : i.val < c.val.length := by omega
    obtain ⟨⟨x, c'⟩, hrem, -, hv⟩ := LawfulCheck.exists_of_spec
      (alloc.vec.Vec.remove_spec c i (by simpa using hlt))
    refine ⟨{ cur with chain := some c', state := .NeedNext (some (.Overflow i)) }, ?_,
      Or.inr ⟨head, c', by simp [Holds, he, ho], ?_⟩⟩
    · unfold storage.Cursor.Insts.Commonware_storageIndexCursor.delete
      simp [hs, hp, hw, hg, hu, hc, core.option.Option.as_mut, hrem, giveBack_eq]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      simp only [orderM, hv, rev_eraseIdx _ _ hlt, show m + 2 - 1 = m + 1 by omega,
        List.eraseIdx_cons_succ]
      congr 2; omega

/-- Dropping a cursor that deleted the only value returns. -/
theorem drop_removed (hde : ∀ r, ∃ g, ext.telemetry_metrics_DerefRegisteredM_deref_0 r = ok g)
    (hdec : ∀ g, ∃ v, ext.metrics_gauge_Gauge_dec g = ok v) {cur : Cur S} {s : Slot}
    (hs : cur.state = .EntryRemoved) (he : cur.entry = some s) :
    ∃ r, storage.Cursor.drop_glue U64.Insts.CoreHashHash core.cmp.EqU64 core.marker.CopyU64 SI BI
      ext cur = ok r := by
  obtain ⟨g, hg⟩ := hde cur.keys
  obtain ⟨u, hu⟩ := hdec g
  unfold storage.Cursor.drop_glue storage.Cursor.Insts.CoreOpsDropDrop.drop
  simp [hs, he, hg, hu, core.option.Option.take, core.option.Option.unwrap,
    Slot.Insts.Commonware_storageIndexStorageIndexEntryU64U64.remove]

end

variable (DI : core.default.Default S) {h : S} (hd : DI.default = ok h) (m : Metrics)
  (chain : claims.inputs.Chain)

/-- The cursor the harness starts from. -/
theorem start_at (k1 k2 k3) : At chain.key chain.head chain.chain h
    ({ entry := some ⟨chain.key, chain.head⟩, overflow := ovm chain.key chain.chain h,
       chain := none, state := .NeedNext none, keys := k1, items := k2, pruned := k3 } : Cur S) 0 :=
  ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

include hd

theorem visit_spec (fits : chain.chain.val.length + 2 ≤ Usize.max) :
    visit BI DI ext m chain ⦃ r =>
      r.val = orderM chain.head chain.chain.val ++ [chain.head] ⦄ := by
  unfold visit slot storage.Cursor.new
  simp only [overflow_eq BI DI hd, bind_tc_eq, bind_ok, uncurry_apply_pair]
  step with visit_at BI ext _ _ (alloc.vec.Vec.new _) _ 0 (start_at chain _ _ _) (Nat.zero_add _) (by simp) fits
    as ⟨seen, cur1, h1, h2⟩
  obtain ⟨hr, he⟩ := left_eq BI h2.holds
  simp only [hr, storage.Cursor.impl.entry, left, he, Bool.false_eq_true, if_false, bind_tc_eq, bind_ok, uncurry_apply_pair]
  have hl : seen.val.length < Usize.max := by rw [h1]; simp; omega
  step as ⟨seen1, seen1_post⟩
  obtain ⟨d, hdr, -⟩ := LawfulCheck.exists_of_spec (drop_spec BI ext h2.holds)
  simp [hdr, seen1_post, h1]

theorem updated_spec (steps : Std.Usize) (new : Std.U64) (h1 : 1 ≤ steps.val)
    (h2 : steps.val ≤ chain.chain.val.length + 1) :
    updated BI DI ext m chain steps new ⦃ r => ∃ head' c',
      r = (some head', ovm chain.key c' h) ∧ orderM head' c'.val =
        (orderM chain.head chain.chain.val).set (steps.val - 1) new ⦄ := by
  unfold updated slot storage.Cursor.new
  simp only [overflow_eq BI DI hd, bind_tc_eq, bind_ok, uncurry_apply_pair]
  step with updated_at BI ext steps.val (fun c => c.overflow) steps 0#usize _ (fun _ => rfl)
    (start_at chain _ _ _) (by simp) h2 as ⟨o, hm, o1, s1, k1, k2, k3, back, ha, hb⟩
  obtain ⟨cur', head', c', hu, hh, hl⟩ := cupdate_at BI ha h1 new
  simp only [hu, bind_tc_eq, bind_ok, uncurry_apply_pair]
  obtain ⟨hr, he⟩ := left_eq BI hh
  simp only [hr, storage.Cursor.impl.entry, left, he, Bool.false_eq_true, if_false, bind_tc_eq, bind_ok, uncurry_apply_pair]
  step with drop_spec BI ext hh as ⟨cur2, b2, hd1, hd2⟩
  exact ⟨head', c', by simp [hb, hd1, hd2, hl]⟩

theorem inserted_spec (hde : ∀ r, ∃ g, ext.telemetry_metrics_DerefRegisteredM_deref_0 r = ok g)
    (hinc : ∀ g, ∃ v, ext.metrics_gauge_Gauge_inc g = ok v) (steps : Std.Usize) (new : Std.U64)
    (h1 : 1 ≤ steps.val) (fits : chain.chain.val.length + 1 ≤ Usize.max) :
    inserted BI DI ext m chain steps new ⦃ r => ∃ c' : alloc.vec.Vec Std.U64,
      r = (some chain.head, ovm chain.key c' h) ∧ orderM chain.head c'.val =
        (orderM chain.head chain.chain.val).insertIdx
          (min steps.val (chain.chain.val.length + 1)) new ⦄ := by
  unfold inserted slot storage.Cursor.new
  simp only [overflow_eq BI DI hd, bind_tc_eq, bind_ok, uncurry_apply_pair]
  step with inserted_at BI ext steps.val (fun c => c.overflow) steps 0#usize _ (fun _ => rfl)
    (start_at chain _ _ _) (by simp) (by simp) as ⟨o, hm, o1, s1, k1, k2, k3, back, ha, hb⟩
  obtain ⟨cur', c', hu, hh, hl⟩ : ∃ cur' c', cinsert BI ext ⟨o, hm, o1, s1, k1, k2, k3⟩ new =
      ok (cur', giveBack ⟨o, hm, o1, s1, k1, k2, k3⟩) ∧ Holds chain.key chain.head c' h cur' ∧
      orderM chain.head c'.val = (orderM chain.head chain.chain.val).insertIdx
        (min steps.val (chain.chain.val.length + 1)) new := by
    rcases ha with ⟨hle, ha⟩ | ⟨hlt, ha⟩
    · rw [min_eq_left hle]
      exact cinsert_at BI ext hde hinc ha h1 new fits
    · rw [min_eq_right (by omega)]
      exact cinsert_end BI ext hde hinc ha new fits
  simp only [hu, bind_tc_eq, bind_ok, uncurry_apply_pair]
  obtain ⟨hr, he⟩ := left_eq BI hh
  simp only [hr, storage.Cursor.impl.entry, left, he, Bool.false_eq_true, if_false, bind_tc_eq, bind_ok, uncurry_apply_pair]
  step with drop_spec BI ext hh as ⟨cur2, b2, hd1, hd2⟩
  exact ⟨c', by simp [hb, hd1, hd2, hl]⟩

theorem deleted_spec (hde : ∀ r, ∃ g, ext.telemetry_metrics_DerefRegisteredM_deref_0 r = ok g)
    (hdc : ∀ r, ∃ g, ext.telemetry_metrics_DerefRegisteredM_deref_1 r = ok g)
    (hdec : ∀ g, ∃ v, ext.metrics_gauge_Gauge_dec g = ok v)
    (hinc : ∀ g, ∃ v, ext.metrics_counter_Counter_inc g = ok v) (steps : Std.Usize)
    (h1 : 1 ≤ steps.val) (h2 : steps.val ≤ chain.chain.val.length + 1) :
    deleted BI DI ext m chain steps ⦃ r =>
      (chain.chain.val = [] ∧ r.1 = none) ∨ ∃ head' c',
        r = (some head', ovm chain.key c' h) ∧ orderM head' c'.val =
          (orderM chain.head chain.chain.val).eraseIdx (steps.val - 1) ⦄ := by
  unfold deleted slot storage.Cursor.new
  simp only [overflow_eq BI DI hd, bind_tc_eq, bind_ok, uncurry_apply_pair]
  step with deleted_at BI ext steps.val (fun c => c.overflow) steps 0#usize _ (fun _ => rfl)
    (start_at chain _ _ _) (by simp) h2 as ⟨o, hm, o1, s1, k1, k2, k3, back, ha, hb⟩
  obtain ⟨cur', hu, ⟨hn, hs, he⟩ | ⟨head', c', hh, hl⟩⟩ := cdelete_at BI ext hde hdc hdec hinc ha h1
  · obtain ⟨⟨cur2, b2⟩, hdr⟩ := drop_removed BI ext hde hdec hs he
    simp [hu, hdr, storage.Cursor.removes_entry, storage.State.removes_entry, hs,
      storage.Cursor.impl.entry, he, left, hn]
  · simp only [hu, bind_tc_eq, bind_ok, uncurry_apply_pair]
    obtain ⟨hr, he⟩ := left_eq BI hh
    simp only [hr, storage.Cursor.impl.entry, left, he, Bool.false_eq_true, if_false, bind_tc_eq, bind_ok, uncurry_apply_pair]
    step with drop_spec BI ext hh as ⟨cur2, b2, hd1, hd2⟩
    exact Or.inr ⟨head', c', by simp [hb, hd1, hd2, hl]⟩

end commonware_storage.index.formal
