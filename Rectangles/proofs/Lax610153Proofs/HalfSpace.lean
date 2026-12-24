import Lax610153.Banks
import Lax610153Proofs.MixedResults

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors
open Lax610153.Groups Lax610153.Atlas Lax610153.Patterns Lax610153.Orders
open Lax610153.Panels Lax610153.Banks

/-- A union of tiles on one side of a supporting line has interior clear of the rod. -/
theorem side_clear {C : Set Cell} {i : Rod}
    (bank : (∀ R ∈ C, positive i R) ∨ (∀ R ∈ C, negative i R)) :
    Disjoint (interior (area C)) (points i.bar) := by
  have projection : IsOpenMap (fun p : Point => coord p i.bar.vertical) := by
    cases hv : i.bar.vertical
    · simpa [coord, hv] using (isOpenMap_snd : IsOpenMap (@Prod.snd ℝ ℝ))
    · simpa [coord, hv] using (isOpenMap_fst : IsOpenMap (@Prod.fst ℝ ℝ))
  rw [Set.disjoint_left]
  intro p hp hi
  have level : coord p i.bar.vertical = i.bar.level := by
    cases hv : i.bar.vertical <;> simp [points, trace, coord, hv] at hi ⊢
    · exact hi.2
    · exact hi.1
  rcases bank with pos | neg
  · have bound : area C ⊆ (fun q => coord q i.bar.vertical) ⁻¹' Set.Ici i.bar.level := by
      intro q hq
      obtain ⟨R, hR, hq'⟩ := Set.mem_iUnion₂.mp hq
      exact pos R hR q hq'
    have h := projection.interior_preimage_subset_preimage_interior (interior_mono bound hp)
    rw [interior_Ici] at h
    exact (ne_of_gt (show i.bar.level < coord p i.bar.vertical from h)) level
  · have bound : area C ⊆ (fun q => coord q i.bar.vertical) ⁻¹' Set.Iic i.bar.level := by
      intro q hq
      obtain ⟨R, hR, hq'⟩ := Set.mem_iUnion₂.mp hq
      exact neg R hR q hq'
    have h := projection.interior_preimage_subset_preimage_interior (interior_mono bound hp)
    rw [interior_Iic] at h
    exact (ne_of_lt (show coord p i.bar.vertical < i.bar.level from h)) level

/-- A single tile has interior clear of all original rods. -/
theorem singleton_clear {B R : Cell} {D : Set Rod} {E : Set Stroke}
    (t : Tile B (walls B D E) R) :
    Disjoint (interior (area {R})) (drawing D) := by
  have one : area ({R} : Set Cell) = boxSet R := by
    simp [area]
  rw [one, boxSet, interior_prod_eq, interior_Icc, interior_Icc, ← openBox]
  exact t.empty.mono_right (fun _ hp => Or.inl (Or.inr hp))

end Lax610153Proofs
