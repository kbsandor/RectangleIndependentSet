import Lax610153.GridIndex
import Lax610153Proofs.CornerProjection
import Lax610153Proofs.CellLinked

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid Lax610153.GridIndex

/-- Every boundary edge lies on an axis through a corner of the mosaic.
The number of its occupied boundary axes in either direction is at
most its boundary complexity. -/
theorem edge_axes {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g) (W : Finset Site) :
    ∃ X Y : Finset ℤ, X.card ≤ sides (mosaic f g W) ∧ Y.card ≤ sides (mosaic f g W) ∧
      (∀ p, hor W p → p.2 ∈ Y) ∧ ∀ p, ver W p → p.1 ∈ X := by
  classical
  let P := mosaic f g W
  have reg : IsRegion P := mosaic_region hf hg W
  let C := (corners_finite reg).toFinset
  have siteFor (z : Point × Bool) (hz : z ∈ corners P) := grid_corners hf hg W hz
  choose! site same using siteFor
  let X := C.image fun z => (site z).1
  let Y := C.image fun z => (site z).2
  have size : C.card = sides P := (Set.ncard_eq_toFinset_card _ (corners_finite reg)).symm
  refine ⟨X, Y, Finset.card_image_le.trans size.le, Finset.card_image_le.trans size.le, ?_, ?_⟩
  · intro p edge
    have changes : ¬ (quadrant P (node f g p) true true ↔ quadrant P (node f g p) true false) := by
      change ¬ (quadrant (mosaic f g W) (node f g p) true true ↔
        quadrant (mosaic f g W) (node f g p) true false)
      rw [cell_quadrant hf hg, cell_quadrant hf hg]
      exact edge
    obtain ⟨z, hz, axis⟩ := (corner_projection reg (node f g p)).2 ⟨true, changes⟩
    have eq : (site z).2 = p.2 := hg.injective ((congrArg Prod.snd (same z hz)).trans axis)
    exact eq ▸ Finset.mem_image_of_mem _ ((corners_finite reg).mem_toFinset.mpr hz)
  · intro p edge
    have changes : ¬ (quadrant P (node f g p) true true ↔ quadrant P (node f g p) false true) := by
      change ¬ (quadrant (mosaic f g W) (node f g p) true true ↔
        quadrant (mosaic f g W) (node f g p) false true)
      rw [cell_quadrant hf hg, cell_quadrant hf hg]
      exact edge
    obtain ⟨z, hz, axis⟩ := (corner_projection reg (node f g p)).1 ⟨true, changes⟩
    have eq : (site z).1 = p.1 := hf.injective ((congrArg Prod.fst (same z hz)).trans axis)
    exact eq ▸ Finset.mem_image_of_mem _ ((corners_finite reg).mem_toFinset.mpr hz)

/-- A corner changes occupancy across one edge in each axis direction.
Those boundary edges supply the two coordinates of the corner. -/
theorem corner_on_edge_axes {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (X Y : Finset ℤ) (horAxis : ∀ p, hor W p → p.2 ∈ Y)
    (verAxis : ∀ p, ver W p → p.1 ∈ X) :
    ∀ z ∈ corners (mosaic f g W), z.1.1 ∈ X.image f ∧ z.1.2 ∈ Y.image g := by
  classical
  rintro ⟨q, b⟩ corner
  obtain ⟨p, eq⟩ := grid_corners hf hg W corner
  change node f g p = q at eq
  subst q
  have px : p.1 ∈ X := by
    by_contra missing
    have same (u : Bool) : quadrant (mosaic f g W) (node f g p) true u ↔
        quadrant (mosaic f g W) (node f g p) false u := by
      rw [cell_quadrant hf hg, cell_quadrant hf hg]
      by_contra changed
      exact missing (verAxis (p.1, if u then p.2 else p.2 - 1) changed)
    simp only [corners, Set.mem_ofPred_eq] at corner
    rw [propext (same true), propext (same false)] at corner
    tauto
  have py : p.2 ∈ Y := by
    by_contra missing
    have same (r : Bool) : quadrant (mosaic f g W) (node f g p) r true ↔
        quadrant (mosaic f g W) (node f g p) r false := by
      rw [cell_quadrant hf hg, cell_quadrant hf hg]
      by_contra changed
      exact missing (horAxis ((if r then p.1 else p.1 - 1), p.2) changed)
    simp only [corners, Set.mem_ofPred_eq] at corner
    rw [propext (same true), propext (same false)] at corner
    tauto
  exact ⟨Finset.mem_image_of_mem f px, Finset.mem_image_of_mem g py⟩

private theorem occupied_edge_pair {W C : Finset Site} (sub : C ⊆ W) {p q : Site}
    (childChanges : ¬ (p ∈ C ↔ q ∈ C)) (parentSame : p ∈ W ↔ q ∈ W) :
    p ∈ W ∧ q ∈ W := by
  by_cases pChild : p ∈ C
  · exact ⟨sub pChild, parentSame.mp (sub pChild)⟩
  · have qChild : q ∈ C := by
      by_contra missing
      exact childChanges (iff_of_false pChild missing)
    exact ⟨parentSame.mpr (sub qChild), sub qChild⟩

/-- The child inherits the parent axes and needs new axes only for edges
separating two occupied parent cells. A grid trace of the dividing arc
can supply those internal axes. -/
theorem child_corner_axes {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {W C : Finset Site} (sub : C ⊆ W) (X Y cutX cutY : Finset ℤ)
    (parentHor : ∀ p, hor W p → p.2 ∈ Y) (parentVer : ∀ p, ver W p → p.1 ∈ X)
    (cutHor : ∀ p, p ∈ W → (p.1, p.2 - 1) ∈ W → hor C p → p.2 ∈ cutY)
    (cutVer : ∀ p, p ∈ W → (p.1 - 1, p.2) ∈ W → ver C p → p.1 ∈ cutX) :
    ∀ z ∈ corners (mosaic f g C), z.1.1 ∈ (X ∪ cutX).image f ∧
      z.1.2 ∈ (Y ∪ cutY).image g := by
  classical
  apply corner_on_edge_axes hf hg C (X ∪ cutX) (Y ∪ cutY)
  · intro p child
    by_cases parent : hor W p
    · exact Finset.mem_union_left _ (parentHor p parent)
    · have pair := occupied_edge_pair sub child (not_not.mp parent)
      exact Finset.mem_union_right _ (cutHor p pair.1 pair.2 child)
  · intro p child
    by_cases parent : ver W p
    · exact Finset.mem_union_left _ (parentVer p parent)
    · have pair := occupied_edge_pair sub child (not_not.mp parent)
      exact Finset.mem_union_right _ (cutVer p pair.1 pair.2 child)

end Lax610153Proofs
