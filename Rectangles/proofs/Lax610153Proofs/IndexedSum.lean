import Lax610153Proofs.PairingTheorem

open scoped BigOperators

namespace Lax610153Proofs

private theorem indexed_sum {α δ : Type} {U : Set α} (fu : U.Finite)
    (I : α → Set δ) (finite : ∀ i ∈ U, (I i).Finite) :
    let J := {z : α × δ | z.1 ∈ U ∧ z.2 ∈ I z.1}
    J.Finite ∧ J.ncard ≤ ∑ i ∈ fu.toFinset, (I i).ncard := by
  classical
  intro J
  let fiber (i : α) := (fun v : δ => (i, v)) '' I i
  have union : J = ⋃ i ∈ U, fiber i := by
    ext ⟨i, v⟩
    simp [J, fiber, and_comm]
  have count (i : α) : (fiber i).ncard = (I i).ncard :=
    Set.ncard_image_of_injective (I i) (fun _ _ h => congrArg Prod.snd h)
  rw [union]
  refine ⟨fu.biUnion (fun i hi => (finite i hi).image _), ?_⟩
  simpa only [fu.mem_toFinset, count] using fu.toFinset.set_ncard_biUnion_le fiber

private theorem sum_key_fibers {α β : Type} {U : Set α} {S : Set β}
    (fu : U.Finite) (fs : S.Finite) (key : β → α) :
    (∑ i ∈ fu.toFinset, {z ∈ S | key z = i}.ncard) ≤ S.ncard := by
  classical
  have card (i : α) :
      {z ∈ S | key z = i}.ncard = (fs.toFinset.filter fun z => key z = i).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    simp only [fs.mem_toFinset]
  simp_rw [card]
  rw [Finset.sum_card_fiberwise_eq_card_filter fs.toFinset fu.toFinset key,
    Set.ncard_eq_toFinset_card S fs]
  exact Finset.card_filter_le _ _

/-- Sum primary and secondary fibre bounds, with weight two on secondary
occurrences and an allowance of one cell per index. -/
theorem indexed_total {α β γ δ : Type} {U : Set α} {S : Set β} {T : Set γ}
    (fu : U.Finite) (fs : S.Finite) (ft : T.Finite) (key : β → α) (other : γ → α)
    (I : α → Set δ)
    (cell : ∀ i ∈ U, (I i).Finite ∧
      (I i).ncard ≤ {z ∈ S | key z = i}.ncard + 2 * {z ∈ T | other z = i}.ncard + 1) :
    let J := {z : α × δ | z.1 ∈ U ∧ z.2 ∈ I z.1}
    J.Finite ∧ J.ncard ≤ S.ncard + 2 * T.ncard + U.ncard := by
  classical
  intro J
  obtain ⟨finite, summed⟩ := indexed_sum fu I (fun i hi => (cell i hi).1)
  refine ⟨finite, summed.trans ?_⟩
  calc
    (∑ i ∈ fu.toFinset, (I i).ncard) ≤
        ∑ i ∈ fu.toFinset, ({z ∈ S | key z = i}.ncard + 2 * {z ∈ T | other z = i}.ncard + 1) :=
      Finset.sum_le_sum fun i hi => (cell i (fu.mem_toFinset.mp hi)).2
    _ = (∑ i ∈ fu.toFinset, {z ∈ S | key z = i}.ncard) +
        2 * (∑ i ∈ fu.toFinset, {z ∈ T | other z = i}.ncard) + U.ncard := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.card_eq_sum_ones, ← Set.ncard_eq_toFinset_card U fu]
    _ ≤ S.ncard + 2 * T.ncard + U.ncard := Nat.add_le_add_right
      (Nat.add_le_add (sum_key_fibers fu fs key) (Nat.mul_le_mul_left 2 (sum_key_fibers fu ft other))) _

/-- A uniform bound on each indexed set gives a product bound on all cells. -/
theorem indexed_const {α δ : Type} {U : Set α} (fu : U.Finite) (I : α → Set δ) (n : ℕ)
    (cell : ∀ i ∈ U, (I i).Finite ∧ (I i).ncard ≤ n) :
    let J := {z : α × δ | z.1 ∈ U ∧ z.2 ∈ I z.1}
    J.Finite ∧ J.ncard ≤ n * U.ncard := by
  classical
  intro J
  obtain ⟨finite, summed⟩ := indexed_sum fu I (fun i hi => (cell i hi).1)
  refine ⟨finite, summed.trans ?_⟩
  calc
    (∑ i ∈ fu.toFinset, (I i).ncard) ≤ ∑ _i ∈ fu.toFinset, n :=
      Finset.sum_le_sum fun i hi => (cell i (fu.mem_toFinset.mp hi)).2
    _ = n * U.ncard := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), ← Set.ncard_eq_toFinset_card U fu, Nat.mul_comm]

end Lax610153Proofs
