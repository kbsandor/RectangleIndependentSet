import Lax610153.Arms
import Lax610153Proofs.MixedResults
import Lax610153Proofs.SectorCard

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups
open Lax610153.Atlas Lax610153.Patterns Lax610153.Orders Lax610153.Panels
open Lax610153.Banks Lax610153.Arms

/-- Affected rods inject into the supporting lines of the selected tiles. -/
theorem affected_count {B : Cell} {D : Set Rod} (h : Diagram B D) (M : Set Rod)
    {K : Set Cell} (fin : K.Finite) : (affected D M K).ncard ≤ 4 * K.ncard := by
  let line (i : Rod) : Bool × ℝ := (i.bar.vertical, i.bar.level)
  let support (z : Cell × Dir) : Bool × ℝ := (z.2.1, edge (normalAxis z.1 z.2.1) z.2.2)
  let sides := K ×ˢ (Set.univ : Set Dir)
  have finiteSides : sides.Finite := fin.prod Set.finite_univ
  have maps (i : Rod) (hi : i ∈ affected D M K) : line i ∈ support '' sides := by
    obtain ⟨_, R, hR, a, ha⟩ := hi
    exact ⟨(R, i.bar.vertical, a), ⟨hR, Set.mem_univ _⟩, Prod.ext rfl ha⟩
  have injective : Set.InjOn line (affected D M K) := by
    intro i hi j hj eq
    by_contra ne
    have hv : i.bar.vertical = j.bar.vertical := congrArg Prod.fst eq
    have hl : i.bar.level = j.bar.level := congrArg Prod.snd eq
    exact no_parallel (h.generic i hi.1.1 j hj.1.1 ne) hv 0 0 (by simp [along, hv, hl])
  calc
    (affected D M K).ncard ≤ (support '' sides).ncard :=
      Set.ncard_le_ncard_of_injOn line maps injective (finiteSides.image support)
    _ ≤ sides.ncard := Set.ncard_image_le finiteSides
    _ = 4 * K.ncard := by
      rw [product_count fin, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]

/-- At most two strokes can come from any affected rod. -/
theorem affected_tip_count {B : Cell} {D M : Set Rod} {E : Set Stroke}
    (h : Diagram B D) (hist : Drawn B D E) {K : Set Cell} (fin : K.Finite) :
    {w ∈ E | w.tip.rod ∈ affected D M K}.ncard ≤ 8 * K.ncard := by
  let A := affected D M K
  let pairs := A ×ˢ (Set.univ : Set Bool)
  have finiteA : A.Finite := h.finite.subset fun _ hi => hi.1.1
  let f (w : Stroke) : Rod × Bool := (w.tip.rod, w.tip.high)
  have injective : Set.InjOn f {w ∈ E | w.tip.rod ∈ A} := by
    intro v hv w hw eq
    apply (drawn_info hist).2.2 hv.1 hw.1
    exact congrArg (fun p : Rod × Bool => Tip.mk p.1 p.2) eq
  calc
    {w ∈ E | w.tip.rod ∈ A}.ncard ≤ pairs.ncard :=
      Set.ncard_le_ncard_of_injOn f (fun _ hw => ⟨hw.2, Set.mem_univ _⟩) injective
        (finiteA.prod Set.finite_univ)
    _ = A.ncard * 2 := by rw [product_count finiteA, Fintype.card_bool]
    _ ≤ 8 * K.ncard := by
      have bound := affected_count h M fin
      change A.ncard ≤ 4 * K.ncard at bound
      omega

end Lax610153Proofs
