import Lax610153Proofs.EdgeAxes
import Lax610153Proofs.BoundaryNet
import Lax610153Proofs.RegionGrid
import Lax610153Proofs.MarkerFrontier

/-!
# Charge marker boxes to the supporting axes of an orthogonal frontier
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.PlaneNet
open scoped Classical

/-- The frontier of a region lies on at most its boundary complexity many
supporting lines in each direction, even where several cells meet. -/
theorem region_frontier_axes {P : Region} (reg : IsRegion P) :
    ∃ X Y : Finset ℝ, X.card ≤ sides P ∧ Y.card ≤ sides P ∧
      ∀ p ∈ frontier P, p.1 ∈ X ∨ p.2 ∈ Y := by
  obtain ⟨f, g, W, hf, hg, rfl⟩ := region_grid reg
  obtain ⟨X, Y, xCount, yCount, horAxis, verAxis⟩ := edge_axes hf hg W
  refine ⟨X.image f, Y.image g, Finset.card_image_le.trans xCount,
    Finset.card_image_le.trans yCount, ?_⟩
  have horizontal (p : Site) (he : hor W p) {z : Point}
      (on : z ∈ Set.uIcc (node f g p) (node f g (east p))) :
      z.2 ∈ Y.image g := by
    rw [horizontal_edge_eq hf] at on
    exact (Set.mem_singleton_iff.mp on.2).symm ▸ Finset.mem_image_of_mem g (horAxis p he)
  have vertical (p : Site) (he : ver W p) {z : Point}
      (on : z ∈ Set.uIcc (node f g p) (node f g (north p))) :
      z.1 ∈ X.image f := by
    rw [vertical_edge_eq hg] at on
    exact (Set.mem_singleton_iff.mp on.1).symm ▸ Finset.mem_image_of_mem f (verAxis p he)
  intro z hz
  rw [← boundary_lines hf hg W] at hz
  obtain ⟨p, q, e, on⟩ := hz
  rcases e with ⟨he, rfl⟩ | ⟨he, rfl⟩ | ⟨he, rfl⟩ | ⟨he, rfl⟩
  · exact Or.inr (horizontal p he on)
  · exact Or.inr (horizontal q he (by rwa [Set.uIcc_comm]))
  · exact Or.inl (vertical p he on)
  · exact Or.inl (vertical q he (by rwa [Set.uIcc_comm]))

private theorem marker_axis_charges {ι : Type} (V : Finset ι) {I : ι → Set ℝ}
    (apart : (V : Set ι).PairwiseDisjoint I) (A : Finset ℝ) :
    ∃ E : Finset ι, E.card ≤ A.card ∧ ∀ i ∈ V, i ∉ E → Disjoint (I i) (A : Set ℝ) := by
  have forLine (c : ℝ) (_ : c ∈ A) :
      ∃ J : Finset ι, J.card ≤ 1 ∧ ∀ i ∉ J, i ∈ V → c ∉ I i := by
    let J := V.filter (fun i => c ∈ I i)
    refine ⟨J, Finset.card_le_one.mpr ?_, ?_⟩
    · intro i hi j hj
      by_contra ne
      exact Set.disjoint_left.mp
        (apart (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 ne)
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    · exact fun i out hi hit => out (Finset.mem_filter.mpr ⟨hi, hit⟩)
  obtain ⟨E, count, safe⟩ := collect_fixed A 1 (fun c i => i ∈ V → c ∉ I i) forLine
  refine ⟨E, by simpa using count, ?_⟩
  exact fun i hi out => Set.disjoint_left.mpr fun c hit hc => safe i out c hc hi hit

/-- Pairwise disjoint coordinate projections permit at most one marker box on
each supporting line. Every remaining box lies in one side of the frontier.
The bound uses actual corners and holds for all representations of the region. -/
theorem marker_frontier_sides {ι : Type} (V : Finset ι) (H : ι → Box ℝ)
    (hx : (V : Set ι).PairwiseDisjoint (fun i => Set.Icc (H i).x.lo (H i).x.hi))
    (hy : (V : Set ι).PairwiseDisjoint (fun i => Set.Icc (H i).y.lo (H i).y.hi))
    {P : Region} (reg : IsRegion P) :
    ∃ E : Finset ι, E.card ≤ 2 * sides P ∧ ∀ i ∈ V, i ∉ E →
      boxSet (H i) ⊆ interior P ∨ Disjoint (boxSet (H i)) P := by
  obtain ⟨X, Y, xCount, yCount, axes⟩ := region_frontier_axes reg
  obtain ⟨L, costL, safeL⟩ := marker_axis_charges V hx X
  obtain ⟨R, costR, safeR⟩ := marker_axis_charges V hy Y
  have cost := Finset.card_union_le L R
  refine ⟨L ∪ R, by omega, ?_⟩
  intro i hi out
  have avoid : Disjoint (boxSet (H i)) (frontier P) := by
    apply Set.disjoint_left.mpr
    intro p hp atP
    rcases axes p atP with inX | inY
    · exact Set.disjoint_left.mp (safeL i hi (fun h => out (Finset.mem_union_left _ h))) hp.1 inX
    · exact Set.disjoint_left.mp (safeR i hi (fun h => out (Finset.mem_union_right _ h))) hp.2 inY
  have closed := region_isClosed reg
  have twoSides : boxSet (H i) ⊆ interior P ∪ Pᶜ := by
    intro p hp
    by_cases hit : p ∈ P
    · exact Or.inl (by
        by_contra no
        exact Set.disjoint_left.mp avoid hp ⟨subset_closure hit, no⟩)
    · exact Or.inr hit
  have conn : IsPreconnected (boxSet (H i)) := isPreconnected_Icc.prod isPreconnected_Icc
  have sep : Disjoint (interior P) Pᶜ :=
    Set.disjoint_left.mpr fun _ h no => no (interior_subset h)
  rcases IsPreconnected.subset_or_subset isOpen_interior closed.isOpen_compl sep twoSides conn
    with inside | outside
  · exact Or.inl inside
  · exact Or.inr (Set.disjoint_left.mpr fun _ h q => outside h q)

end Lax610153Proofs
