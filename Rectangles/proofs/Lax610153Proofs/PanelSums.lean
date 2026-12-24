import Lax610153Proofs.IndexedSum

open scoped BigOperators

namespace Lax610153Proofs

private theorem panel_indexed_sum {α δ : Type} {U : Set α} (fu : U.Finite)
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

private theorem panel_key_fibers {α β : Type} {U : Set α} {S : Set β}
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

/-- Sum the local allowances of both types over the panel indices. -/
theorem panel_sums {α β γ δ : Type} {U : Set α} {S : Set β} {T : Set γ}
    (fu : U.Finite) (fs : S.Finite) (ft : T.Finite) (key : β → α) (other : γ → α)
    (I : α → Set δ)
    (cell : ∀ i ∈ U, (I i).Finite ∧
      (I i).ncard ≤ 4 * {z ∈ S | key z = i}.ncard + 4 * {z ∈ T | other z = i}.ncard + 3) :
    let J := {z : α × δ | z.1 ∈ U ∧ z.2 ∈ I z.1}
    J.Finite ∧ J.ncard ≤ 4 * S.ncard + 4 * T.ncard + 3 * U.ncard := by
  classical
  intro J
  obtain ⟨finite, summed⟩ := panel_indexed_sum fu I (fun i hi => (cell i hi).1)
  refine ⟨finite, summed.trans ?_⟩
  have allowance : (∑ _i ∈ fu.toFinset, (3 : ℕ)) = 3 * U.ncard := by
    rw [Finset.sum_const_nat (fun _ _ => rfl), ← Set.ncard_eq_toFinset_card U fu, Nat.mul_comm]
  calc
    (∑ i ∈ fu.toFinset, (I i).ncard) ≤
        ∑ i ∈ fu.toFinset,
          (4 * {z ∈ S | key z = i}.ncard + 4 * {z ∈ T | other z = i}.ncard + 3) :=
      Finset.sum_le_sum fun i hi => (cell i (fu.mem_toFinset.mp hi)).2
    _ = 4 * (∑ i ∈ fu.toFinset, {z ∈ S | key z = i}.ncard) +
        4 * (∑ i ∈ fu.toFinset, {z ∈ T | other z = i}.ncard) + 3 * U.ncard := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, allowance]
    _ ≤ 4 * S.ncard + 4 * T.ncard + 3 * U.ncard :=
      Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul_left 4 (panel_key_fibers fu fs key))
          (Nat.mul_le_mul_left 4 (panel_key_fibers fu ft other))) _

end Lax610153Proofs
