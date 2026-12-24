import Lax610153Proofs.IndexedSum
import Lax610153Proofs.MotionBoxes

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Groups Lax610153.Regions Lax610153.Panels

/-- At most two rectangles per slice suffice to cover all the slice regions. -/
theorem slice_boxes {ι : Type} (W : Set ι) (fin : W.Finite)
    (M : ι → Lax610153.Slices.Motion) (valid : ∀ i ∈ W, (M i).valid) :
    ∃ F : Set Cell, F.Finite ∧ F.ncard ≤ 2 * W.ncard ∧ (∀ R ∈ F, proper R) ∧
      area F = ⋃ i ∈ W, (M i).region := by
  classical
  have boxes (i : ι) (hi : i ∈ W) :
      ∃ F : Set Cell, F.Finite ∧ F.ncard ≤ 2 ∧ (∀ R ∈ F, proper R) ∧ area F = (M i).region := by
    obtain ⟨F, finite, count, size, _, union⟩ := motion_boxes (valid i hi)
    exact ⟨F, finite, count, size, union⟩
  choose! piece finite count sizes union using boxes
  let J : Set (ι × Cell) := {z | z.1 ∈ W ∧ z.2 ∈ piece z.1}
  let F := Prod.snd '' J
  obtain ⟨jFinite, jCount⟩ := indexed_const fin piece 2 (fun i hi => ⟨finite i hi, count i hi⟩)
  refine ⟨F, jFinite.image _, (Set.ncard_image_le jFinite).trans jCount, ?_, ?_⟩
  · rintro R ⟨⟨i, Q⟩, ⟨hi, hQ⟩, rfl⟩
    exact sizes i hi Q hQ
  · ext p
    constructor
    · intro hp
      obtain ⟨R, ⟨⟨i, Q⟩, ⟨hi, hQ⟩, rfl⟩, inQ⟩ := Set.mem_iUnion₂.mp hp
      have inSlice : p ∈ area (piece i) := Set.mem_iUnion₂.mpr ⟨Q, hQ, inQ⟩
      exact Set.mem_iUnion₂.mpr ⟨i, hi, union i hi ▸ inSlice⟩
    · intro hp
      obtain ⟨i, hi, inSlice⟩ := Set.mem_iUnion₂.mp hp
      obtain ⟨Q, hQ, inQ⟩ := Set.mem_iUnion₂.mp (union i hi |>.symm ▸ inSlice)
      exact Set.mem_iUnion₂.mpr ⟨Q, ⟨(i, Q), ⟨hi, hQ⟩, rfl⟩, inQ⟩

end Lax610153Proofs
