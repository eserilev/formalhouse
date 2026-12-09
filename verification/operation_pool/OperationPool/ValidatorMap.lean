import OperationPool.Generated

/-!
# `ValidatorMap`

`ValidatorMap<V>` in `beacon_node/operation_pool/src/validator_map.rs` holds the proposer
slashings of the operation pool, and its voluntary exits. It wraps a `HashMap<u64, V>`, and
`insert` computes the key from the value: the index of the validator that the operation is about.

This file proves that the operations of a map are about pairwise distinct validators
(`Keyed.values_pairwise`), for a map built with `new` and `insert`.

Aeneas does not translate `HashMap`: its type and its functions are axioms in `Generated.lean`.
`HashMapModel` states what the proofs assume of them. `ValidatorMap::retain` is not translated
either, and this file says nothing about it.
-/

open Aeneas Aeneas.Std Result

namespace operation_pool

open validator_map

/-- Rust's `HashMap<u64, V>`, the type of the field of a `ValidatorMap`. -/
abbrev U64Map (V : Type) :=
  std.collections.hash.map.HashMap U64 V std.hash.random.RandomState alloc.alloc.Global

/-- The assumptions about Rust's `HashMap<u64, V>`.

Nothing in Lean checks them. They follow the documented behaviour of
`std::collections::HashMap`. -/
structure HashMapModel (V : Type) where
  /-- The entries of a map: each key with its value, in the order the map iterates them. -/
  entries : U64Map V → List (U64 × V)
  /-- Assumption: `HashMap::new` never panics, and returns a map with no entry. -/
  new_eq : ∃ map, std.collections.hash.map.HashMapKVRandomStateGlobal.new U64 V = ok map ∧
    entries map = []
  /-- Assumption: `HashMap::insert` never panics. The map then holds the new entry and the
  entries it had under other keys, in some order. -/
  insert_eq : ∀ (map : U64Map V) (key : U64) (value : V), ∃ old map',
    std.collections.hash.map.HashMap.insert core.cmp.EqU64 U64.Insts.CoreHashHash
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher map key value =
      ok (old, map') ∧
    (entries map').Perm ((key, value) :: (entries map).filter fun entry => entry.1 ≠ key)

variable {V : Type} (model : HashMapModel V) (inst : ValidatorIndexed V)

/-- The operations of a map, in the order `values()` yields them. -/
def validator_map.ValidatorMap.values (map : ValidatorMap V) : List V :=
  (model.entries map.map).map Prod.snd

/-- The invariant of a `ValidatorMap`: the map has one entry per key, and each operation is
stored under the index of its validator. -/
structure Keyed (map : ValidatorMap V) : Prop where
  /-- No two entries have the same key. -/
  distinct : (model.entries map.map).Pairwise fun a b => a.1 ≠ b.1
  /-- The key of an entry is the index of the validator of its operation. -/
  indexed : ∀ entry ∈ model.entries map.map, inst.validator_index entry.2 = ok entry.1

/-- A theorem to formally verify `ValidatorMap::new`. It never panics, and the map it returns
has the invariant. -/
theorem new_keyed : ∃ map, ValidatorMap.new V = ok map ∧ Keyed model inst map := by
  obtain ⟨hm, hnew, hempty⟩ := model.new_eq
  refine ⟨{ map := hm }, by simp [ValidatorMap.new, hnew], ?_, ?_⟩ <;> simp [hempty]

/-- A theorem to formally verify `ValidatorMap::insert`. When the index of the validator can be
read from the operation, `insert` never panics, and it keeps the invariant. The operations of
the map are then the new one and operations the map had. -/
theorem insert_keyed {map : ValidatorMap V} (hkeyed : Keyed model inst map) {value : V}
    {index : U64} (hindex : inst.validator_index value = ok index) :
    ∃ old map', ValidatorMap.insert inst map value = ok (old, map') ∧ Keyed model inst map' ∧
      ∀ w ∈ map'.values model, w = value ∨ w ∈ map.values model := by
  obtain ⟨old, hm, hinsert, hperm⟩ := model.insert_eq map.map index value
  refine ⟨old, { map := hm }, by simp [ValidatorMap.insert, hindex, hinsert], ⟨?_, ?_⟩, ?_⟩
  · rw [hperm.pairwise_iff fun hab => hab.symm]
    refine List.pairwise_cons.mpr ⟨fun entry hentry => ?_, hkeyed.distinct.sublist
      List.filter_sublist⟩
    have hne : entry.1 ≠ index := by simpa using (List.mem_filter.mp hentry).2
    exact fun heq => hne heq.symm
  · intro entry hentry
    rcases List.mem_cons.mp (hperm.mem_iff.mp hentry) with rfl | hentry
    · exact hindex
    · exact hkeyed.indexed entry (List.mem_filter.mp hentry).1
  · intro w hw
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hw
    rcases List.mem_cons.mp (hperm.mem_iff.mp hentry) with rfl | hentry
    · exact Or.inl rfl
    · exact Or.inr (List.mem_map.mpr ⟨entry, (List.mem_filter.mp hentry).1, rfl⟩)

/-- The operations of a map with the invariant are about pairwise distinct validators. -/
theorem Keyed.values_pairwise {map : ValidatorMap V} (hkeyed : Keyed model inst map) :
    -- given 2 operations a and b stored in the ValidatorMap,
    -- their validator index are different
    (map.values model).Pairwise fun a b => inst.validator_index a ≠ inst.validator_index b := by
  unfold ValidatorMap.values
  rw [List.pairwise_map]
  refine hkeyed.distinct.imp_of_mem fun {a b} ha hb hne heq => ?_
  rw [hkeyed.indexed a ha, hkeyed.indexed b hb, Result.ok.injEq] at heq
  exact hne heq

end operation_pool
