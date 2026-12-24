import Lax610153Proofs.ChainCount
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Preorder.Finite

namespace Lax610153Proofs

private structure PathPrefix {α β γ : Type} [PartialOrder β] (C : Set α)
    (s t : α → β) (A : α → Set γ) (band : β → β → Set γ) (i j : α) (U : Set α) :
    Prop where
  inside : U ⊆ C
  first_mem : i ∈ U
  last_mem : j ∈ U
  span : (⋃ k ∈ U, A k) = band (s i) (t j)
  ends : ∀ k ∈ U, s i ≤ s k ∧ t k ≤ t j
  apart : ∀ k ∈ U, ∀ l ∈ U, k = l ∨ t k ≤ s l ∨ t l ≤ s k
  prev : ∀ k ∈ U, k ≠ i → ∃ l ∈ U, t l = s k
  next : ∀ k ∈ U, k ≠ j → ∃ l ∈ U, t k = s l

private theorem prefix_insert {α β γ : Type} [PartialOrder β] {C U : Set α}
    {s t : α → β} {A : α → Set γ} {band : β → β → Set γ} {i j q : α}
    (h : PathPrefix C s t A band i j U) (hq : q ∈ C) (joins : t j = s q)
    (step : ∀ k ∈ C, s k < t k)
    (glue : ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C,
      t i = s j → s k ≤ s i → band (s k) (t i) ∪ A j = band (s k) (t j)) :
    PathPrefix C s t A band i q (insert q U) := by
  have gap {k : α} (hk : k ∈ U) : t k ≤ s q := (h.ends k hk).2.trans_eq joins
  refine ⟨Set.insert_subset hq h.inside, Set.mem_insert_of_mem q h.first_mem,
    Set.mem_insert q U, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.biUnion_insert, Set.union_comm, h.span]
    exact glue j (h.inside h.last_mem) q hq i (h.inside h.first_mem) joins
      (h.ends j h.last_mem).1
  · intro k hk
    rcases Set.mem_insert_iff.mp hk with eq | hU
    · subst k
      exact ⟨(h.ends j h.last_mem).1.trans ((step j (h.inside h.last_mem)).le.trans_eq joins), le_rfl⟩
    · exact ⟨(h.ends k hU).1, (gap hU).trans (step q hq).le⟩
  · intro k hk l hl
    rcases Set.mem_insert_iff.mp hk with eq | hU
    · subst k
      rcases Set.mem_insert_iff.mp hl with eq | hU
      · exact Or.inl eq.symm
      · exact Or.inr (Or.inr (gap hU))
    · rcases Set.mem_insert_iff.mp hl with eq | hUl
      · subst l
        exact Or.inr (Or.inl (gap hU))
      · exact h.apart k hU l hUl
  · intro k hk ne
    rcases Set.mem_insert_iff.mp hk with eq | hU
    · subst k
      exact ⟨j, Set.mem_insert_of_mem q h.last_mem, joins⟩
    · obtain ⟨l, hl, eq⟩ := h.prev k hU ne
      exact ⟨l, Set.mem_insert_of_mem q hl, eq⟩
  · intro k hk ne
    have hU := (Set.mem_insert_iff.mp hk).resolve_left ne
    by_cases last : k = j
    · subst k
      exact ⟨q, Set.mem_insert q U, joins⟩
    · obtain ⟨l, hl, eq⟩ := h.next k hU last
      exact ⟨l, Set.mem_insert_of_mem q hl, eq⟩

theorem path_glue {α β γ : Type} [PartialOrder β] {C : Set α} (fin : C.Finite)
    (any : C.Nonempty) (s t : α → β) (A : α → Set γ) (band : β → β → Set γ)
    (step : ∀ i ∈ C, s i < t i) (start : Set.InjOn s C) (finish : Set.InjOn t C)
    (edge : ∀ i ∈ C, A i = band (s i) (t i))
    (glue : ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C,
      t i = s j → s k ≤ s i → band (s k) (t i) ∪ A j = band (s k) (t j))
    (linked : ∀ U : Set α, U ⊆ C → U.Nonempty → U ≠ C →
      ∃ i ∈ U, ∃ j ∈ C, j ∉ U ∧ (t i = s j ∨ t j = s i)) :
    ∃ i ∈ C, ∃ j ∈ C, (⋃ k ∈ C, A k) = band (s i) (t j) ∧
      (∀ k ∈ C, s i ≤ s k ∧ t k ≤ t j) ∧
      (∀ k ∈ C, ∀ l ∈ C, k = l ∨ t k ≤ s l ∨ t l ≤ s k) := by
  obtain ⟨i, first⟩ := fin.exists_minimalFor s C any
  let candidates : Set (Set α) := {U | ∃ j, PathPrefix C s t A band i j U}
  have finiteCandidates : candidates.Finite := fin.powerset.subset
    (fun _ ⟨_, h⟩ => h.inside)
  have seed : PathPrefix C s t A band i i {i} := by
    refine ⟨Set.singleton_subset_iff.mpr first.1, Set.mem_singleton i,
      Set.mem_singleton i, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Set.biUnion_singleton] using edge i first.1
    · intro k hk
      obtain rfl := Set.mem_singleton_iff.mp hk
      exact ⟨le_rfl, le_rfl⟩
    · intro k hk l hl
      exact Or.inl ((Set.mem_singleton_iff.mp hk).trans (Set.mem_singleton_iff.mp hl).symm)
    · intro k hk ne
      exact (ne (Set.mem_singleton_iff.mp hk)).elim
    · intro k hk ne
      exact (ne (Set.mem_singleton_iff.mp hk)).elim
  obtain ⟨U, maximal⟩ := finiteCandidates.exists_maximal ⟨{i}, i, seed⟩
  obtain ⟨j, h⟩ := maximal.1
  have full : U = C := by
    by_contra proper
    obtain ⟨p, hp, q, hq, out, joins | joins⟩ :=
      linked U h.inside ⟨i, h.first_mem⟩ proper
    · have last : p = j := by
        by_contra notLast
        obtain ⟨l, hl, leq⟩ := h.next p hp notLast
        have leqQ : l = q := start (h.inside hl) hq (leq.symm.trans joins)
        exact out (leqQ ▸ hl)
      subst p
      have larger : insert q U ∈ candidates :=
        ⟨q, prefix_insert h hq joins step glue⟩
      exact out (maximal.2 larger (Set.subset_insert q U) (Set.mem_insert q U))
    · by_cases atFirst : p = i
      · subst p
        exact first.not_prop_of_lt ((step q hq).trans_eq joins) hq
      · obtain ⟨l, hl, eq⟩ := h.prev p hp atFirst
        have leqQ : l = q := finish (h.inside hl) hq (eq.trans joins.symm)
        exact out (leqQ ▸ hl)
  subst U
  exact ⟨i, h.first_mem, j, h.last_mem, h.span, h.ends, h.apart⟩

end Lax610153Proofs
