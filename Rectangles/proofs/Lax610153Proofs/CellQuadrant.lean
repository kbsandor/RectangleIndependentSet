import Lax610153.CellGrid
import Lax610153Proofs.Grid

/-!
# Quadrants and interior points of an integer-indexed grid
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.CellGrid

private theorem index_from_interior {f : ℤ → ℝ} (hf : StrictMono f)
    {i j : ℤ} {t : ℝ} (hi : t ∈ Set.Ioo (f i) (f (i + 1)))
    (hj : t ∈ Set.Icc (f j) (f (j + 1))) : i = j := by
  rcases lt_trichotomy i j with ij | eq | ji
  · exact (hi.2.not_ge ((hf.monotone (show i + 1 ≤ j by omega)).trans hj.1)).elim
  · exact eq
  · exact (hi.1.not_ge (hj.2.trans (hf.monotone (show j + 1 ≤ i by omega)))).elim

theorem square_interior_unique {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p q : Site} {x : Point} (hx : x ∈ interior (boxSet (square f g p)))
    (hy : x ∈ boxSet (square f g q)) : p = q := by
  rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc] at hx
  exact Prod.ext (index_from_interior hf hx.1 hy.1) (index_from_interior hg hx.2 hy.2)

private def axisGap (f : ℤ → ℝ) (p : ℤ) (r : Bool) : ℝ :=
  if r then f (p + 1) - f p else f p - f (p - 1)

private theorem axisGap_pos {f : ℤ → ℝ} (hf : StrictMono f) (p : ℤ) (r : Bool) :
    0 < axisGap f p r := by
  cases r
  · exact sub_pos.mpr (hf (by omega))
  · exact sub_pos.mpr (hf (by omega))

private theorem near_axis {f : ℤ → ℝ} {p : ℤ} {r : Bool} {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (axisGap f p r)) :
    offset (f p) t r ∈ Set.Ioo (f (if r then p else p - 1)) (f ((if r then p else p - 1) + 1)) := by
  obtain ⟨pos, room⟩ := ht
  cases r <;> simp only [axisGap, offset, Bool.false_eq_true, if_false, if_true,
    sub_add_cancel, Set.mem_Ioo] at room ⊢ <;> constructor <;> linarith

theorem cell_quadrant {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) (r u : Bool) :
    quadrant (mosaic f g W) (node f g p) r u ↔ incident p r u ∈ W := by
  have gx := axisGap_pos hf p.1 r
  have gy := axisGap_pos hg p.2 u
  have inward {x y : ℝ} (hx : x ∈ Set.Ioo 0 (axisGap f p.1 r))
      (hy : y ∈ Set.Ioo 0 (axisGap g p.2 u)) :
      (offset (node f g p).1 x r, offset (node f g p).2 y u) ∈
        interior (boxSet (square f g (incident p r u))) := by
    rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨near_axis hx, near_axis hy⟩
  constructor
  · rintro ⟨δ, δpos, around⟩
    obtain ⟨x, xpos, xlt⟩ := exists_between (lt_min δpos gx)
    obtain ⟨y, ypos, ylt⟩ := exists_between (lt_min δpos gy)
    obtain ⟨q, hq, atQ⟩ := Set.mem_iUnion₂.mp
      (around x ⟨xpos, xlt.trans_le (min_le_left _ _)⟩ y ⟨ypos, ylt.trans_le (min_le_left _ _)⟩)
    have eq := square_interior_unique hf hg
      (inward ⟨xpos, xlt.trans_le (min_le_right _ _)⟩ ⟨ypos, ylt.trans_le (min_le_right _ _)⟩) atQ
    exact eq.symm ▸ hq
  · intro mem
    refine ⟨min (axisGap f p.1 r) (axisGap g p.2 u), lt_min gx gy, ?_⟩
    intro x hx y hy
    exact Set.mem_iUnion₂.mpr ⟨incident p r u, mem, interior_subset
      (inward ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩ ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩)⟩

theorem grid_corners {f g : ℤ → ℝ} (_hf : StrictMono f) (_hg : StrictMono g)
    (W : Finset Site) {z : Point × Bool} (hz : z ∈ corners (mosaic f g W)) :
    ∃ p : Site, node f g p = z.1 := by
  classical
  let e := (Fintype.equivFin ↥W).symm
  let A (i : Fin (Fintype.card ↥W)) := square f g (e i).val
  have eq : mosaic f g W = ⋃ i, boxSet (A i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp, atP⟩ := Set.mem_iUnion₂.mp hx
      refine Set.mem_iUnion.mpr ⟨e.symm ⟨p, hp⟩, ?_⟩
      simpa only [A, e.apply_symm_apply] using atP
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion₂.mpr ⟨(e i).val, (e i).property, hi⟩
  rw [eq] at hz
  obtain ⟨⟨i, hx⟩, ⟨j, hy⟩⟩ := corners_grid A hz
  have xx : ∃ a : ℤ, f a = z.1.1 := by
    rcases hx with lo | hi
    · exact ⟨(e i).val.1, lo.symm⟩
    · exact ⟨(e i).val.1 + 1, hi.symm⟩
  have yy : ∃ b : ℤ, g b = z.1.2 := by
    rcases hy with lo | hi
    · exact ⟨(e j).val.2, lo.symm⟩
    · exact ⟨(e j).val.2 + 1, hi.symm⟩
  obtain ⟨a, ha⟩ := xx
  obtain ⟨b, hb⟩ := yy
  exact ⟨(a, b), Prod.ext ha hb⟩

end Lax610153Proofs
