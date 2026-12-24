import Lax610153Proofs.ChildPorts
import Lax610153Proofs.Climb
import Lax610153Proofs.Grid

namespace Lax610153Proofs
open Lax610153.Predecessor Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Extensions Lax610153.Regions Lax610153.Groups Lax610153.Panels
open Lax610153.Atlas Lax610153.Arms Lax610153.Fragments Lax610153.PanelLemma
open Lax610153.Sweeps Lax610153.Subdivision Lax610153.Children

variable {B : Cell} {A : Source B} {N : Layout B} {G : Family A N} {C : Set Cell}

private noncomputable def childEdgeCoordinates {k : ℕ} (I : Fin k → Interval ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ.image fun i => (I i).lo) ∪ (Finset.univ.image fun i => (I i).hi)

private theorem childEdgeCoordinates_few {k : ℕ} (I : Fin k → Interval ℝ) (hk : k ≤ 2) :
    (childEdgeCoordinates I).card ≤ 4 := by
  classical
  have count (f : Fin k → ℝ) : (Finset.univ.image f).card ≤ k :=
    Finset.card_image_le.trans_eq (by simp)
  unfold childEdgeCoordinates
  exact (Finset.card_union_le _ _).trans
    ((Nat.add_le_add (count fun i => (I i).lo) (count fun i => (I i).hi)).trans (by omega))

private theorem childEdgeCoordinates_mem {k : ℕ} (I : Fin k → Interval ℝ) (i : Fin k) :
    (I i).lo ∈ childEdgeCoordinates I ∧ (I i).hi ∈ childEdgeCoordinates I := by
  classical
  unfold childEdgeCoordinates
  exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

theorem child_complexity (hc : C ∈ G.U) : IsRegion (area C) ∧ sides (area C) ≤ 32 := by
  classical
  obtain ⟨fin, small, properBoxes, _, _⟩ := G.boxes C hc
  let := fin.fintype
  let k := Fintype.card ↥C
  let e : Fin k ≃ ↥C := (Fintype.equivFin ↥C).symm
  let R (i : Fin k) : Cell := (e i).1
  have hk : k ≤ 2 := by
    change Fintype.card ↥C ≤ 2
    rwa [Set.fintypeCard_eq_ncard]
  have region : area C = ⋃ i, boxSet (R i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨Q, hQ, hzQ⟩ := Set.mem_iUnion₂.mp hz
      exact Set.mem_iUnion.mpr ⟨e.symm ⟨Q, hQ⟩, by
        simpa only [R, Equiv.apply_symm_apply] using hzQ⟩
    · intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion₂.mpr ⟨R i, (e i).2, hi⟩
  refine ⟨⟨k, R, fun i => properBoxes (R i) (e i).2, region⟩, ?_⟩
  rw [region]
  let X := childEdgeCoordinates fun i => (R i).x
  let Y := childEdgeCoordinates fun i => (R i).y
  have boundX : X.card ≤ 4 := childEdgeCoordinates_few _ hk
  have boundY : Y.card ≤ 4 := childEdgeCoordinates_few _ hk
  have bound := grid_bound R X Y
    (childEdgeCoordinates_mem fun i => (R i).x)
    (childEdgeCoordinates_mem fun i => (R i).y)
  exact bound.trans (Nat.mul_le_mul_right 2 (Nat.mul_le_mul boundX boundY))

theorem child_protrusions (hc : C ∈ G.U) : (protrusions N.M N.E C).ncard ≤ 2 := by
  have parent := G.parent C hc
  have contained := child_subset hc
  have sub : protrusions N.M N.E C ⊆ protrusions N.M N.E (G.host C) := by
    rintro w ⟨hw, iw, x, bx, touch, noSupport⟩
    have touchHost : (arm w.tip x ∩ interior (area (G.host C))).Nonempty := by
      obtain ⟨p, onArm, inChild⟩ := touch
      exact ⟨p, onArm, interior_mono contained inChild⟩
    refine ⟨hw, iw, x, bx, touchHost, ?_⟩
    intro held
    have assigned := assigned_inside hc parent ⟨hw, iw, x, bx, held⟩ bx touch
    exact noSupport (child_support hc assigned bx)
  have finite : (protrusions N.M N.E (G.host C)).Finite :=
    (drawn_info N.plan.done.1).1.subset (fun _ hw => hw.1)
  exact (Set.ncard_le_ncard sub finite).trans (N.til.extra (G.host C) parent)

end Lax610153Proofs
