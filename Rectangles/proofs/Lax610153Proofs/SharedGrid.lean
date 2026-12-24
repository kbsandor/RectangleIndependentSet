import Lax610153Proofs.RegionGrid
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

/-- All boxes with side coordinates on the chosen axes can be tiled by
cells of those axes, using one finite cell set for their union. -/
theorem boxes_on_axes {ι : Type*} [Fintype ι] {f g : ℤ → ℝ}
    (hf : StrictMono f) (hg : StrictMono g) (Q : ι → Box ℝ)
    (properQ : ∀ i, proper (Q i))
    (xAxis : ∀ i, (Q i).x.lo ∈ Set.range f ∧ (Q i).x.hi ∈ Set.range f)
    (yAxis : ∀ i, (Q i).y.lo ∈ Set.range g ∧ (Q i).y.hi ∈ Set.range g) :
    ∃ W : Finset Site, (⋃ i, boxSet (Q i)) = mosaic f g W := by
  choose l hl using fun i => Set.mem_range.mp (xAxis i).1
  choose r hr using fun i => Set.mem_range.mp (xAxis i).2
  choose b hb using fun i => Set.mem_range.mp (yAxis i).1
  choose t ht using fun i => Set.mem_range.mp (yAxis i).2
  let W (i : ι) := (Finset.Ico (l i) (r i)).product (Finset.Ico (b i) (t i))
  have box (i : ι) : mosaic f g (W i) = boxSet (Q i) := by
    have lr : l i < r i := hf.lt_iff_lt.mp (by rw [hl i, hr i]; exact (properQ i).1)
    have bt : b i < t i := hg.lt_iff_lt.mp (by rw [hb i, ht i]; exact (properQ i).2)
    change mosaic f g ((Finset.Ico (l i) (r i)).product (Finset.Ico (b i) (t i))) = boxSet (Q i)
    rw [rectangle_mosaic hf hg lr bt, hl i, hr i, hb i, ht i]
  refine ⟨Finset.univ.biUnion W, Set.Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    rw [← box i] at hi
    obtain ⟨q, hq, inCell⟩ := Set.mem_iUnion₂.mp hi
    exact Set.mem_iUnion₂.mpr ⟨q, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩, inCell⟩
  · intro z hz
    obtain ⟨q, hq, inCell⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨i, _, inW⟩ := Finset.mem_biUnion.mp hq
    have inTile : z ∈ mosaic f g (W i) := Set.mem_iUnion₂.mpr ⟨q, inW, inCell⟩
    exact Set.mem_iUnion.mpr ⟨i, box i ▸ inTile⟩

private theorem shifted_axis_range (f : ℤ → ℝ) (l : ℤ) :
    Set.range (fun j : ℤ => f (j-1+l)) = Set.range f := by
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j-1+l,rfl⟩
  · rintro ⟨j,rfl⟩
    refine ⟨j-l+1, ?_⟩
    change f ((j-l+1)-1+l) = f j
    rw [show (j-l+1)-1+l = j by omega]

private theorem cell_interval (a : ℤ) : Finset.Ico 1 (a+1) = Finset.Icc 1 a := by
  ext j
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- A frame and a finite family of regions share a single grid. Both
lower frame sides have index one, so the frame cells form a product of
two closed integer intervals starting at one. -/
theorem shared_grid {B : Box ℝ} (V : Finset Region) (size : proper B)
    (reg : ∀ T ∈ V, IsRegion T) :
    ∃ (f g : ℤ → ℝ) (a b : ℤ) (U : Region → Finset Site),
      StrictMono f ∧ StrictMono g ∧ 0<a ∧ 0<b ∧
      boxSet B = mosaic f g ((Finset.Icc 1 a).product (Finset.Icc 1 b)) ∧
      ∀ T ∈ V, T = mosaic f g (U T) := by
  choose n A properA regionEq using fun T : ↥V => reg T T.2
  let J := (Σ T : ↥V, Fin (n T)) ⊕ Unit
  let Q : J → Box ℝ
    | .inl ⟨T,i⟩ => A T i
    | .inr _ => B
  let coords (I : J → Interval ℝ) : Finset ℝ :=
    (Finset.univ.image fun k => (I k).lo) ∪ (Finset.univ.image fun k => (I k).hi)
  have ends (I : J → Interval ℝ) (k : J) :
      (I k).lo ∈ coords I ∧ (I k).hi ∈ coords I :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩
  obtain ⟨F, hF, xRep⟩ := grid_axes (coords fun j => (Q j).x)
  obtain ⟨G, hG, yRep⟩ := grid_axes (coords fun j => (Q j).y)
  have frameX := ends (fun j => (Q j).x) (.inr ())
  have frameY := ends (fun j => (Q j).y) (.inr ())
  obtain ⟨left, atLeft⟩ := xRep B.x.lo frameX.1
  obtain ⟨right, atRight⟩ := xRep B.x.hi frameX.2
  obtain ⟨bottom, atBottom⟩ := yRep B.y.lo frameY.1
  obtain ⟨top, atTop⟩ := yRep B.y.hi frameY.2
  let a := right-left
  let b := top-bottom
  let f (j : ℤ) := F (j-1+left)
  let g (j : ℤ) := G (j-1+bottom)
  have ha : 0 < a := sub_pos.mpr (hF.lt_iff_lt.mp (by rw [atLeft, atRight]; exact size.1))
  have hb : 0 < b := sub_pos.mpr (hG.lt_iff_lt.mp (by rw [atBottom, atTop]; exact size.2))
  have hf : StrictMono f := fun _ _ h => hF (by omega)
  have hg : StrictMono g := fun _ _ h => hG (by omega)
  have tile (T : ↥V) : ∃ W : Finset Site, T.1 = mosaic f g W := by
    rw [regionEq T]
    apply boxes_on_axes hf hg (A T) (properA T)
    · intro j
      have hx := ends (fun k => (Q k).x) (.inl ⟨T,j⟩)
      change (A T j).x.lo ∈ Set.range (fun k : ℤ => F (k-1+left)) ∧
        (A T j).x.hi ∈ Set.range (fun k : ℤ => F (k-1+left))
      rw [shifted_axis_range]
      exact ⟨xRep _ hx.1, xRep _ hx.2⟩
    · intro j
      have hy := ends (fun k => (Q k).y) (.inl ⟨T,j⟩)
      change (A T j).y.lo ∈ Set.range (fun k : ℤ => G (k-1+bottom)) ∧
        (A T j).y.hi ∈ Set.range (fun k : ℤ => G (k-1+bottom))
      rw [shifted_axis_range]
      exact ⟨yRep _ hy.1, yRep _ hy.2⟩
  choose tiled tiledEq using tile
  let U (T : Region) := if h : T ∈ V then tiled ⟨T,h⟩ else ∅
  refine ⟨f,g,a,b,U,hf,hg,ha,hb,?_,?_⟩
  · have leftEq : f 1 = B.x.lo := by
      change F (1-1+left) = B.x.lo
      simpa only [sub_self, zero_add] using atLeft
    have rightEq : f (a+1) = B.x.hi := by
      change F ((a+1)-1+left) = B.x.hi
      rw [show (a+1)-1+left = right by dsimp [a]; omega, atRight]
    have bottomEq : g 1 = B.y.lo := by
      change G (1-1+bottom) = B.y.lo
      simpa only [sub_self, zero_add] using atBottom
    have topEq : g (b+1) = B.y.hi := by
      change G ((b+1)-1+bottom) = B.y.hi
      rw [show (b+1)-1+bottom = top by dsimp [b]; omega, atTop]
    rw [← cell_interval a, ← cell_interval b,
      rectangle_mosaic hf hg (show 1<a+1 by omega) (show 1<b+1 by omega),
      leftEq, rightEq, bottomEq, topEq]
  · intro T hT
    simpa only [U, dif_pos hT] using tiledEq ⟨T,hT⟩

end Lax610153Proofs
