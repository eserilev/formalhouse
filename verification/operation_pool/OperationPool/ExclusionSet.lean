import OperationPool.Generated

/-!
# The exclusion set

`get_slashings_and_exits` in `beacon_node/operation_pool/src/lib.rs` leaves out of a block the
exit of every validator in a set: the validators that the slashings of the block can slash. Two
functions add to that set:

* `insert_proposer_slashing_indices` adds the proposer index of each proposer slashing.
* `insert_common_attesting_indices` adds each index that is in both attestations of an attester
  slashing.

This file proves that each function adds exactly those indices, and that the set built with them
holds all of them (`exclusionSet_covers`).

Aeneas does not translate `HashSet`: its type and its functions are axioms in `Generated.lean`.
`HashSetModel` states what the proofs assume of them.
-/

open Aeneas Aeneas.Std Result

namespace operation_pool

open types.slashing.proposer_slashing (ProposerSlashing)

/-- Rust's `HashSet<u64>`, the type of the exclusion set. -/
abbrev IndexSet : Type :=
  std.collections.hash.set.HashSet U64 std.hash.random.RandomState alloc.alloc.Global

/-- The assumptions about Rust's `HashSet<u64>`.

Nothing in Lean checks them. They follow the documented behaviour of
`std::collections::HashSet`. -/
structure HashSetModel where
  /-- `mem set index`: the index is in the set. -/
  mem : IndexSet → U64 → Prop
  /-- Assumption: `HashSet::with_capacity` never panics, and returns a set with no index. -/
  with_capacity_eq : ∀ capacity : Usize, ∃ set,
    std.collections.hash.set.HashSetTRandomStateGlobal.with_capacity U64 capacity = ok set ∧
    ∀ index, ¬ mem set index
  /-- Assumption: `HashSet::insert` never panics. The set then holds the new index and the
  indices it had. -/
  insert_eq : ∀ (set : IndexSet) (value : U64), ∃ added set',
    std.collections.hash.set.HashSet.insert core.cmp.EqU64 U64.Insts.CoreHashHash
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher set value =
      ok (added, set') ∧
    ∀ index, mem set' index ↔ index = value ∨ mem set index
  /-- Assumption: `HashSet::contains` never panics, and returns whether the index is in the
  set. -/
  contains_eq : ∀ (set : IndexSet) (value : U64), ∃ found,
    std.collections.hash.set.HashSet.contains core.cmp.EqU64 U64.Insts.CoreHashHash
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
        (core.borrow.Borrow.Blanket U64) U64.Insts.CoreHashHash core.cmp.EqU64 set value =
      ok found ∧
    (found = true ↔ mem set value)

variable (model : HashSetModel)

/-- `next` on a slice iterator: the element at the cursor, if there is one. -/
theorem slice_iter_next {T : Type} (slice : Slice T) (i : Nat) :
    core.slice.iter.IteratorSliceIter.next ⟨slice, i⟩ =
      match slice.val[i]? with
      | some x => ok (some x, ⟨slice, i + 1⟩)
      | none => ok (none, ⟨slice, i⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases h : i < slice.val.length
  · simp [h]
    rfl
  · simp [h]

/-! ## Proposer slashings -/

/-- The loop adds the proposer index of every slashing from position `i` on. -/
theorem insert_proposer_slashing_indices_loop_eq (slice : Slice ProposerSlashing) :
    ∀ (n i : Nat) (s : IndexSet), slice.val.length - i = n →
      ∃ s', insert_proposer_slashing_indices_loop ⟨slice, i⟩ s = ok s' ∧
        ∀ x, model.mem s' x ↔ model.mem s x ∨
          ∃ slashing ∈ slice.val.drop i,
            slashing.signed_header_1.message.proposer_index = x := by
  intro n
  induction n with
  | zero =>
    intro i s hn
    have hnone : slice.val[i]? = none := List.getElem?_eq_none (by omega)
    refine ⟨s, ?_, ?_⟩
    · rw [insert_proposer_slashing_indices_loop, slice_iter_next, hnone]
      simp
    · intro x
      simp [List.drop_eq_nil_of_le (show slice.val.length ≤ i by omega)]
  | succ n ih =>
    intro i s hn
    have hi : i < slice.val.length := by omega
    have hsome : slice.val[i]? = some slice.val[i] := List.getElem?_eq_getElem hi
    obtain ⟨b, s1, hins, hs1⟩ :=
      model.insert_eq s slice.val[i].signed_header_1.message.proposer_index
    obtain ⟨s', hs', hmem⟩ := ih (i + 1) s1 (by omega)
    refine ⟨s', ?_, ?_⟩
    · rw [insert_proposer_slashing_indices_loop, slice_iter_next, hsome]
      simp [hins, hs']
    · intro x
      rw [hmem, hs1, List.drop_eq_getElem_cons hi]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ((rfl | hx) | hx)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
      · rintro (hx | hx | hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl hx.symm)
        · exact Or.inr hx

/-- A theorem to formally verify `insert_proposer_slashing_indices`. It never panics, and the set
then holds the indices it had and the proposer index of each slashing. -/
theorem insert_proposer_slashing_indices_eq (s : IndexSet) (slashings : Slice ProposerSlashing) :
    -- insert_proposer_slashing_indices never panics
    -- the theorem says this function adds the proposer index of every slashing to the set
    ∃ s', insert_proposer_slashing_indices s slashings = ok s' ∧
      -- for all i: i is in the set (s') after the call if and only if i is in the set (s) before; OR
      ∀ i, model.mem s' i ↔ model.mem s i ∨
        -- i is the proposer index of one of the slashings
        ∃ slashing ∈ slashings.val, slashing.signed_header_1.message.proposer_index = i := by
  obtain ⟨s', hs', hmem⟩ :=
    insert_proposer_slashing_indices_loop_eq model slashings slashings.val.length 0 s rfl
  refine ⟨s', ?_, by simpa using hmem⟩
  simp [insert_proposer_slashing_indices,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, hs']

/-! ## Attester slashings -/

/-- The first loop adds the indices of `slice` from position `i` on. -/
theorem insert_common_attesting_indices_loop0_eq (slice : Slice U64) :
    ∀ (n i : Nat) (s : IndexSet), slice.val.length - i = n →
      ∃ s', insert_common_attesting_indices_loop0 ⟨slice, i⟩ s = ok s' ∧
        ∀ x, model.mem s' x ↔ model.mem s x ∨ x ∈ slice.val.drop i := by
  intro n
  induction n with
  | zero =>
    intro i s hn
    have hnone : slice.val[i]? = none := List.getElem?_eq_none (by omega)
    refine ⟨s, ?_, ?_⟩
    · rw [insert_common_attesting_indices_loop0, slice_iter_next, hnone]
      simp
    · intro x
      simp [List.drop_eq_nil_of_le (show slice.val.length ≤ i by omega)]
  | succ n ih =>
    intro i s hn
    have hi : i < slice.val.length := by omega
    have hsome : slice.val[i]? = some slice.val[i] := List.getElem?_eq_getElem hi
    obtain ⟨b, s1, hins, hs1⟩ := model.insert_eq s slice.val[i]
    obtain ⟨s', hs', hmem⟩ := ih (i + 1) s1 (by omega)
    refine ⟨s', ?_, ?_⟩
    · rw [insert_common_attesting_indices_loop0, slice_iter_next, hsome]
      simp [hins, hs']
    · intro x
      rw [hmem, hs1, List.drop_eq_getElem_cons hi]
      simp only [List.mem_cons]
      constructor
      · rintro ((hx | hx) | hx)
        · exact Or.inr (Or.inl hx)
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
      · rintro (hx | hx | hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx

/-- The second loop adds each index of `slice`, from position `i` on, that is in `inFirst`. -/
theorem insert_common_attesting_indices_loop1_eq (slice : Slice U64) (inFirst : IndexSet) :
    ∀ (n i : Nat) (s : IndexSet), slice.val.length - i = n →
      ∃ s', insert_common_attesting_indices_loop1 ⟨slice, i⟩ s inFirst = ok s' ∧
        ∀ x, model.mem s' x ↔
          model.mem s x ∨ (x ∈ slice.val.drop i ∧ model.mem inFirst x) := by
  intro n
  induction n with
  | zero =>
    intro i s hn
    have hnone : slice.val[i]? = none := List.getElem?_eq_none (by omega)
    refine ⟨s, ?_, ?_⟩
    · rw [insert_common_attesting_indices_loop1, slice_iter_next, hnone]
      simp
    · intro x
      simp [List.drop_eq_nil_of_le (show slice.val.length ≤ i by omega)]
  | succ n ih =>
    intro i s hn
    have hi : i < slice.val.length := by omega
    have hsome : slice.val[i]? = some slice.val[i] := List.getElem?_eq_getElem hi
    obtain ⟨b, hcontains, hb⟩ := model.contains_eq inFirst slice.val[i]
    cases b with
    | false =>
      have hnot : ¬ model.mem inFirst slice.val[i] := fun h => by simpa using hb.mpr h
      obtain ⟨s', hs', hmem⟩ := ih (i + 1) s (by omega)
      refine ⟨s', ?_, ?_⟩
      · rw [insert_common_attesting_indices_loop1, slice_iter_next, hsome]
        simp [hcontains, hs']
      · intro x
        rw [hmem, List.drop_eq_getElem_cons hi]
        simp only [List.mem_cons]
        constructor
        · rintro (hx | ⟨hx, hin⟩)
          · exact Or.inl hx
          · exact Or.inr ⟨Or.inr hx, hin⟩
        · rintro (hx | ⟨hx | hx, hin⟩)
          · exact Or.inl hx
          · exact absurd (hx ▸ hin) hnot
          · exact Or.inr ⟨hx, hin⟩
    | true =>
      have hin : model.mem inFirst slice.val[i] := hb.mp rfl
      obtain ⟨b', s1, hins, hs1⟩ := model.insert_eq s slice.val[i]
      obtain ⟨s', hs', hmem⟩ := ih (i + 1) s1 (by omega)
      refine ⟨s', ?_, ?_⟩
      · rw [insert_common_attesting_indices_loop1, slice_iter_next, hsome]
        simp [hcontains, hins, hs']
      · intro x
        rw [hmem, hs1, List.drop_eq_getElem_cons hi]
        simp only [List.mem_cons]
        constructor
        · rintro ((hx | hx) | ⟨hx, hxin⟩)
          · exact Or.inr ⟨Or.inl hx, hx ▸ hin⟩
          · exact Or.inl hx
          · exact Or.inr ⟨Or.inr hx, hxin⟩
        · rintro (hx | ⟨hx | hx, hxin⟩)
          · exact Or.inl (Or.inr hx)
          · exact Or.inl (Or.inl hx)
          · exact Or.inr ⟨hx, hxin⟩

/-- A theorem to formally verify `insert_common_attesting_indices`. It never panics, and the set
then holds the indices it had and the indices that are in both slices. -/
theorem insert_common_attesting_indices_eq (s : IndexSet) (first second : Slice U64) :
    -- the function insert_common_attesting_indices never panics
    ∃ s', insert_common_attesting_indices s first second = ok s' ∧
      -- index i is in the set afterwards if and only if it was there before, or it is in both s and s'
      ∀ i, model.mem s' i ↔ model.mem s i ∨ (i ∈ first.val ∧ i ∈ second.val) := by
  obtain ⟨empty, hempty, hno⟩ := model.with_capacity_eq (Slice.len first)
  obtain ⟨inFirst, hfirst, hinFirst⟩ :=
    insert_common_attesting_indices_loop0_eq model first first.val.length 0 empty rfl
  obtain ⟨s', hs', hmem⟩ :=
    insert_common_attesting_indices_loop1_eq model second inFirst second.val.length 0 s rfl
  refine ⟨s', ?_, ?_⟩
  · simp [insert_common_attesting_indices, hempty,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, hfirst, hs']
  · intro i
    rw [hmem, hinFirst]
    simp [hno, and_comm]

/-! ## The set that `get_slashings_and_exits` builds -/

/--  The calls that build the exclusion set, written by hand.

The function insert_proposer_slashing_indices and insert_common_attesting_indices are
auto generated, but the calls to these two function lives in get_slashings_and_exits, which are not auto translated -/
noncomputable def exclusionSet (initial : IndexSet) (proposerSlashings : Slice ProposerSlashing)
    (attesterIndices : List (Slice U64 × Slice U64)) : Result IndexSet := do
  let withProposers ← insert_proposer_slashing_indices initial proposerSlashings
  attesterIndices.foldlM (fun s p => insert_common_attesting_indices s p.1 p.2) withProposers

/-- The loop over the attester slashings keeps the indices of the set, and adds the common
indices of every pair. -/
theorem insert_common_attesting_indices_foldlM :
    ∀ (pairs : List (Slice U64 × Slice U64)) (s : IndexSet),
      ∃ s', pairs.foldlM (fun s p => insert_common_attesting_indices s p.1 p.2) s = ok s' ∧
        (∀ i, model.mem s i → model.mem s' i) ∧
        ∀ p ∈ pairs, ∀ i, i ∈ p.1.val → i ∈ p.2.val → model.mem s' i
  | [], s => ⟨s, by rw [List.foldlM_nil]; rfl, fun _ h => h, fun _ h => nomatch h⟩
  | p :: rest, s => by
    obtain ⟨s1, hs1, hmem1⟩ := insert_common_attesting_indices_eq model s p.1 p.2
    obtain ⟨s', hs', hkeep, hrest⟩ := insert_common_attesting_indices_foldlM rest s1
    refine ⟨s', by simp [List.foldlM_cons, hs1, hs'], ?_, ?_⟩
    · exact fun i hi => hkeep i ((hmem1 i).mpr (Or.inl hi))
    · intro q hq i hi1 hi2
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hkeep i ((hmem1 i).mpr (Or.inr ⟨hi1, hi2⟩))
      · exact hrest q hq i hi1 hi2

/-- The exclusion set is always built, and it holds every validator that the slashings can
slash: the indices it started with, the proposer index of each proposer slashing, and each index
that is in both attestations of an attester slashing. -/
theorem exclusionSet_covers (initial : IndexSet) (proposerSlashings : Slice ProposerSlashing)
    (attesterIndices : List (Slice U64 × Slice U64)) :
    -- building the set never panics, and the output is excl
    ∃ excl, exclusionSet initial proposerSlashings attesterIndices = ok excl ∧
      -- every index i that is in the starting set is in the final set, nothing is lost
      (∀ i, model.mem initial i → model.mem excl i) ∧
      -- every proposer is covered.
      -- for each chosen proposer slashing, its proposer index is in the final set.
      (∀ slashing ∈ proposerSlashings.val,
        model.mem excl slashing.signed_header_1.message.proposer_index) ∧
      -- for every attester slashing pair p
      -- and every validator index i
      -- if i is in the first list of the pair p (attesting indices of attestation 1), and also in the second list of the pair p
      -- then i is in the final set, so an exit for validator i is left out of the block
      ∀ p ∈ attesterIndices, ∀ i, i ∈ p.1.val → i ∈ p.2.val → model.mem excl i := by
  obtain ⟨s1, hs1, hmem1⟩ := insert_proposer_slashing_indices_eq model initial proposerSlashings
  obtain ⟨s', hs', hkeep, hpairs⟩ :=
    insert_common_attesting_indices_foldlM model attesterIndices s1
  refine ⟨s', by simp [exclusionSet, hs1, hs'], ?_, fun slashing hsl => ?_, hpairs⟩
  · exact fun i hi => hkeep i ((hmem1 i).mpr (Or.inl hi))
  · exact hkeep _ ((hmem1 _).mpr (Or.inr ⟨slashing, hsl, rfl⟩))

end operation_pool
