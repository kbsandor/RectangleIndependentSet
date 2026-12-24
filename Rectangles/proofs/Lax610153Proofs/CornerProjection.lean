import Lax610153Proofs.RegionGrid
import Lax610153Proofs.CellQuadrant
import Mathlib.Tactic.Tauto

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

/-- A finite rectangular region has a grid that also contains a prescribed
point as a grid vertex. -/
theorem region_grid_point {P : Region} (reg : IsRegion P) (p : Point) :
    ∃ (f g : ℤ → ℝ) (W : Finset Site) (z : Site),
      StrictMono f ∧ StrictMono g ∧ mosaic f g W = P ∧ node f g z = p := by
  obtain ⟨n, R, sizes, description⟩ := reg
  let ends (I : Fin n → Interval ℝ) :=
    (Finset.univ.image fun i => (I i).lo) ∪ (Finset.univ.image fun i => (I i).hi)
  have endpoints (I : Fin n → Interval ℝ) (i : Fin n) :
      (I i).lo ∈ ends I ∧ (I i).hi ∈ ends I :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  obtain ⟨f, hf, mapX⟩ := grid_axes (insert p.1 (ends fun i => (R i).x))
  obtain ⟨g, hg, mapY⟩ := grid_axes (insert p.2 (ends fun i => (R i).y))
  obtain ⟨a, ha⟩ := mapX p.1 (Finset.mem_insert_self _ _)
  obtain ⟨b, hb⟩ := mapY p.2 (Finset.mem_insert_self _ _)
  choose l hl using fun i => mapX _ (Finset.mem_insert_of_mem (endpoints (fun j => (R j).x) i).1)
  choose r hr using fun i => mapX _ (Finset.mem_insert_of_mem (endpoints (fun j => (R j).x) i).2)
  choose u hu using fun i => mapY _ (Finset.mem_insert_of_mem (endpoints (fun j => (R j).y) i).1)
  choose v hv using fun i => mapY _ (Finset.mem_insert_of_mem (endpoints (fun j => (R j).y) i).2)
  let cells (i : Fin n) := (Finset.Ico (l i) (r i)).product (Finset.Ico (u i) (v i))
  have each (i : Fin n) : mosaic f g (cells i) = boxSet (R i) := by
    have lr : l i < r i := hf.lt_iff_lt.mp (by rw [hl i, hr i]; exact (sizes i).1)
    have uv : u i < v i := hg.lt_iff_lt.mp (by rw [hu i, hv i]; exact (sizes i).2)
    change mosaic f g ((Finset.Ico (l i) (r i)).product (Finset.Ico (u i) (v i))) = boxSet (R i)
    rw [rectangle_mosaic hf hg lr uv, hl i, hr i, hu i, hv i]
  let W := Finset.univ.biUnion cells
  refine ⟨f, g, W, (a,b), hf, hg, ?_, Prod.ext ha hb⟩
  rw [description]
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, own⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hz
    have mem : x ∈ mosaic f g (cells i) := Set.mem_iUnion₂.mpr ⟨z, hzi, own⟩
    exact Set.mem_iUnion.mpr ⟨i, each i ▸ mem⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have mem : x ∈ mosaic f g (cells i) := (each i).symm ▸ hi
    obtain ⟨z,hz,own⟩ := Set.mem_iUnion₂.mp mem
    exact Set.mem_iUnion₂.mpr ⟨z, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩, own⟩

private theorem first_transition {ι : Type*} (W : Finset ι) (key : ι → ℤ) (L R : ℤ → ι)
    (keyL : ∀ i, key (L i) = i) (keyR : ∀ i, key (R i) = i)
    {i : ℤ} (different : ¬ (L i ∈ W ↔ R i ∈ W)) :
    ∃ j, ¬ (L j ∈ W ↔ R j ∈ W) ∧ (L (j-1) ∈ W ↔ R (j-1) ∈ W) := by
  let J := (W.image key).filter (fun j => ¬ (L j ∈ W ↔ R j ∈ W))
  have recognized (j : ℤ) (diff : ¬ (L j ∈ W ↔ R j ∈ W)) : j ∈ J := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, diff⟩
    by_cases inL : L j ∈ W
    · exact Finset.mem_image.mpr ⟨L j, inL, keyL j⟩
    · have inR : R j ∈ W := by
        by_contra outR
        exact diff (iff_of_false inL outR)
      exact Finset.mem_image.mpr ⟨R j, inR, keyR j⟩
  let j := J.min' ⟨i, recognized i different⟩
  have hj : j ∈ J := J.min'_mem _
  refine ⟨j, (Finset.mem_filter.mp hj).2, ?_⟩
  by_contra diff
  have impossible := J.min'_le (j-1) (recognized (j-1) diff)
  change j ≤ j-1 at impossible
  omega

private theorem mosaic_corner_projection {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (a b : ℤ) :
    let P := mosaic f g W
    let p := node f g (a,b)
    ((∃ u, ¬ (quadrant P p true u ↔ quadrant P p false u)) → ∃ z ∈ corners P, z.1.1 = p.1) ∧
    ((∃ r, ¬ (quadrant P p r true ↔ quadrant P p r false)) → ∃ z ∈ corners P, z.1.2 = p.2) := by
  dsimp only
  have occupancy (i j : ℤ) (r u : Bool) :
      quadrant (mosaic f g W) (node f g (i,j)) r u ↔
        ((if r then i else i-1), (if u then j else j-1)) ∈ W :=
    cell_quadrant hf hg W (i,j) r u
  constructor
  · rintro ⟨u, diff⟩
    rw [occupancy, occupancy] at diff
    have varies : ¬ ((a, (if u then b else b-1)) ∈ W ↔ (a-1, (if u then b else b-1)) ∈ W) := by
      simpa only [if_true, Bool.false_eq_true, if_false] using diff
    obtain ⟨j, above, below⟩ :=
      first_transition W Prod.snd (fun j => (a,j)) (fun j => (a-1,j)) (fun _ => rfl) (fun _ => rfl) varies
    refine ⟨(node f g (a,j),false), ?_, rfl⟩
    simp only [corners, Set.mem_ofPred_eq, occupancy, Bool.false_eq_true, if_false, if_true, true_and]
    tauto
  · rintro ⟨r, diff⟩
    rw [occupancy, occupancy] at diff
    have varies : ¬ (((if r then a else a-1), b) ∈ W ↔ ((if r then a else a-1), b-1) ∈ W) := by
      simpa only [if_true, Bool.false_eq_true, if_false] using diff
    obtain ⟨i, right, left⟩ :=
      first_transition W Prod.fst (fun i => (i,b)) (fun i => (i,b-1)) (fun _ => rfl) (fun _ => rfl) varies
    refine ⟨(node f g (i,b),false), ?_, rfl⟩
    simp only [corners, Set.mem_ofPred_eq, occupancy, Bool.false_eq_true, if_false, if_true, true_and]
    tauto

/-- A change across a vertical or horizontal line forces a corner on that
same coordinate line. -/
theorem corner_projection {P : Region} (reg : IsRegion P) (p : Point) :
    ((∃ u, ¬ (quadrant P p true u ↔ quadrant P p false u)) → ∃ z ∈ corners P, z.1.1 = p.1) ∧
    ((∃ r, ¬ (quadrant P p r true ↔ quadrant P p r false)) → ∃ z ∈ corners P, z.1.2 = p.2) := by
  obtain ⟨f,g,W,⟨a,b⟩,hf,hg,eqP,eqp⟩ := region_grid_point reg p
  rw [← eqP, ← eqp]
  exact mosaic_corner_projection hf hg W a b

end Lax610153Proofs
