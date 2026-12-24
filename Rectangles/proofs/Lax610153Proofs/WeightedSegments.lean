import Lax610153Proofs.WeightedSelection
import Lax610153Proofs.AxisTree

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.SegmentTrees

/-- Weighted segment isolation, revised TeX lines 1028–1037.
The only dissection input is the unweighted segment lemma on indexed
copies. The conclusion uses the original closed segments at the same
boundary budget. -/
theorem weighted_segments {ι : Type} {B : Box ℝ} {S : ι → Segment} {V : Finset ι}
    (size : proper B) (free : Free S V B) (w : ι → ℚ) (nonneg : ∀ i ∈ V, 0 ≤ w i)
    {ρ : ℚ} {W : ℕ} (unweighted : SegmentBound (ι × ℕ) B ρ W) :
    ∃ R ⊆ V, (1 - ρ) * (∑ i ∈ V, w i) ≤ ∑ i ∈ R, w i ∧ isolates S R (boxSet B) W := by
  obtain ⟨R,sub,weight,U,leaf,g,h,tree,inj,frame,inside⟩ :=
    weighted_selection size free w nonneg unweighted
  have image := axis_tree g h tree
  rw [frame] at image
  refine ⟨R,sub,weight,_,fun i => axisMap g h '' leaf i,image,?_,?_⟩
  · intro i hi j hj same
    exact inj hi hj (Set.image_injective.mpr (axisMap g h).injective same)
  intro i hi
  exact ⟨⟨leaf i,(inside i hi).1,rfl⟩,(inside i hi).2⟩

end Lax610153Proofs
