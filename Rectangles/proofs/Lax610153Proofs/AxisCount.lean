import Lax610153.Bands
import Mathlib.Data.Set.Card.Arithmetic

open scoped BigOperators

namespace Lax610153Proofs

/-- A per-panel allowance of twelve per assigned cut and three per panel
sums to the same linear bound over all indexed pieces. -/
theorem axis_count {α β γ : Type} (U : Set α) (F : Set β) (axis : β → α) (I : α → Set γ)
    (fu : U.Finite) (ff : F.Finite) (fi : ∀ a ∈ U, (I a).Finite)
    (bounds : ∀ a ∈ U, (I a).ncard ≤ 12 * {i ∈ F | axis i = a}.ncard + 3) :
    let Q := {p : α × γ | p.1 ∈ U ∧ p.2 ∈ I p.1}
    Q.Finite ∧ Q.ncard ≤ 12 * F.ncard + 3 * U.ncard := by
  classical
  intro Q
  let fiber (a : α) := (fun v : γ => (a, v)) '' I a
  have union : Q = ⋃ a ∈ U, fiber a := by
    ext ⟨a, v⟩
    simp [Q, fiber, and_comm]
  have count (a : α) : (fiber a).ncard = (I a).ncard :=
    Set.ncard_image_of_injective (I a) (fun _ _ eq => congrArg Prod.snd eq)
  have card (a : α) :
      {i ∈ F | axis i = a}.ncard = (ff.toFinset.filter fun i => axis i = a).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    simp only [ff.mem_toFinset]
  have cutCount : (∑ a ∈ fu.toFinset, {i ∈ F | axis i = a}.ncard) ≤ F.ncard := by
    simp_rw [card]
    rw [Finset.sum_card_fiberwise_eq_card_filter ff.toFinset fu.toFinset axis,
      Set.ncard_eq_toFinset_card F ff]
    exact Finset.card_filter_le _ _
  have allowance : (∑ _a ∈ fu.toFinset, (3 : ℕ)) = 3 * U.ncard := by
    rw [Finset.sum_const_nat (fun _ _ => rfl), ← Set.ncard_eq_toFinset_card U fu, Nat.mul_comm]
  rw [union]
  refine ⟨fu.biUnion (fun a ha => (fi a ha).image _), ?_⟩
  calc
    _ ≤ ∑ a ∈ fu.toFinset, (I a).ncard := by
      simpa only [fu.mem_toFinset, count] using fu.toFinset.set_ncard_biUnion_le fiber
    _ ≤ ∑ a ∈ fu.toFinset, (12 * {i ∈ F | axis i = a}.ncard + 3) :=
      Finset.sum_le_sum fun a ha => bounds a (fu.mem_toFinset.mp ha)
    _ = 12 * (∑ a ∈ fu.toFinset, {i ∈ F | axis i = a}.ncard) + 3 * U.ncard := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, allowance]
    _ ≤ 12 * F.ncard + 3 * U.ncard := Nat.add_le_add_right (Nat.mul_le_mul_left 12 cutCount) _

end Lax610153Proofs
