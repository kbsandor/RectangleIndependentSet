import Lax610153.Spines
import Lax610153.Regions

/-!
---
title: Region trees for the segment lemma
type: definition
---
Sections 2 and 2.5 allow several components and holes in this stage.
The index of a leaf is the region itself. Coincident empty leaves
cannot contain any segment and do not affect isolation.
-/
namespace Lax610153.SegmentTrees
open Lax610153.Definitions Lax610153.Regions Lax610153.Spines Lax610153.Ranking

inductive RegionTree (W : ℕ) : Region → Set Region → Prop
  | leaf (P : Region) (reg : IsRegion P) (budget : sides P ≤ W) : RegionTree W P {P}
  | split (P : Region) (children : Finset Region) (V : Region → Set Region)
      (reg : IsRegion P) (ne : children.Nonempty)
      (cover : (⋃ Q ∈ children, Q) = P)
      (apart : (children : Set Region).PairwiseDisjoint interior)
      (budget : sides P + (∑ Q ∈ children, sides Q) ≤ W)
      (below : ∀ Q ∈ children, RegionTree W Q (V Q)) :
      RegionTree W P (⋃ Q ∈ children, V Q)

def isolates {ι : Type} (S : ι → Segment) (T : Finset ι) (P : Region) (W : ℕ) :=
  ∃ (V : Set Region) (leaf : ι → Region), RegionTree W P V ∧ Set.InjOn leaf (T : Set ι) ∧
    ∀ i ∈ T, leaf i ∈ V ∧ points (S i) ⊆ interior (leaf i)

/-- Fixed frame, accuracy and boundary budget in the open segment lemma. -/
def SegmentBound (ι : Type) (B : Box ℝ) (ρ : ℚ) (W : ℕ) :=
  ∀ (S : ι → Segment) (V : Finset ι), Free S V B →
    ∃ T ⊆ V, (1 - ρ) * (V.card : ℚ) ≤ (T.card : ℚ) ∧ isolates S T (boxSet B) W

end Lax610153.SegmentTrees
