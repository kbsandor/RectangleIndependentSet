import Lax610153Proofs.CopyPlacement
import Lax610153.SegmentTrees

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.Spines
open Lax610153.SegmentTrees
open scoped BigOperators

/-- An unweighted segment bound on the finite copies supplies a weighted
selection. One retained copy per original fixes the restoring axis maps. -/
theorem weighted_selection {ι : Type} {B : Box ℝ} {S : ι → Segment} {V : Finset ι}
    (size : proper B) (free : Free S V B) (w : ι → ℚ) (nonneg : ∀ i ∈ V, 0 ≤ w i)
    {ρ : ℚ} {W : ℕ} (unweighted : SegmentBound (ι × ℕ) B ρ W) :
    ∃ R ⊆ V, (1 - ρ) * (∑ i ∈ V, w i) ≤ ∑ i ∈ R, w i ∧
      ∃ (U : Set Region) (leaf : ι → Region) (g h : ℝ ≃o ℝ),
        RegionTree W (boxSet B) U ∧ Set.InjOn leaf (R : Set ι) ∧
        axisMap g h '' boxSet B = boxSet B ∧
        ∀ i ∈ R, leaf i ∈ U ∧ points (S i) ⊆ interior (axisMap g h '' leaf i) := by
  obtain ⟨D, positive, n, scale⟩ := clear_weight_denominators V w nonneg
  obtain ⟨copies, copyFree, direction, order⟩ := copy_placement free n
  obtain ⟨T, subT, enough, U, copyLeaf, tree, distinct, isolated⟩ :=
    unweighted copies (indexed_copies V n) copyFree
  obtain ⟨R, subR, _, ⟨pick, kept⟩, weight⟩ := retained_copy_weights positive scale subT enough
  let representative (i : ι) := (i, pick i)
  have inCopies (i : ι) (hi : i ∈ R) : representative i ∈ indexed_copies V n := subT (kept i hi)
  obtain ⟨g, h, _, _, _, _, frame, restored⟩ :=
    restore_selected_copies (T := copies ∘ representative) size free subR
      (fun i hi => copyFree.inside _ (inCopies i hi))
      (fun i hi => direction _ (inCopies i hi))
      (fun i hi j hj a e f lt =>
        order _ (inCopies i hi) _ (inCopies j hj) a e f lt)
  refine ⟨R, subR, weight, U, copyLeaf ∘ representative, g, h, tree, ?_, frame, ?_⟩
  · intro i hi j hj eq
    have same := distinct (kept i hi) (kept j hj) eq
    exact congrArg Prod.fst same
  · intro i hi
    obtain ⟨member, contained⟩ := isolated (representative i) (kept i hi)
    refine ⟨member, ?_⟩
    rw [← restored i hi, ← axis_image_interior]
    exact Set.image_mono contained

end Lax610153Proofs
