import Lax610153Proofs.FirstContact
import Mathlib.Data.Set.Card

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Combs Lax610153.Regions Lax610153.Extensions

/-- In a complete drawing, each rod contributes exactly two strokes. -/
theorem tip_count {B : Box ℝ} {D : Set Rod} {E : Set Stroke}
    (h : Diagram B D) (done : Complete B D E) : E.ncard = 2 * D.ncard := by
  let mkTip : Rod × Bool → Tip := fun p => ⟨p.1, p.2⟩
  have tipImage : mkTip '' (D ×ˢ (Set.univ : Set Bool)) = tips D := by
    ext e
    constructor
    · rintro ⟨⟨i, b⟩, ⟨hi, _⟩, rfl⟩
      exact hi
    · intro he
      exact ⟨(e.rod, e.high), ⟨he, Set.mem_univ _⟩, rfl⟩
  have mkInj : Function.Injective mkTip := by
    intro a b hab
    exact Prod.ext (congrArg Tip.rod hab) (congrArg Tip.high hab)
  have strokeCard := (drawn_info done.1).2.2.ncard_image
  rw [done.2, ← tipImage, mkInj.injOn.ncard_image] at strokeCard
  have pairs : ((h.finite.toFinset ×ˢ Finset.univ : Finset (Rod × Bool)) : Set (Rod × Bool)) =
      D ×ˢ Set.univ := by rw [Finset.coe_product, h.finite.coe_toFinset, Finset.coe_univ]
  rw [← strokeCard, ← pairs, Set.ncard_coe_finset, Finset.card_product,
    ← Set.ncard_eq_toFinset_card D h.finite, Finset.card_univ, Fintype.card_bool, Nat.mul_comm]

end Lax610153Proofs
