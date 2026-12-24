import Lax610153.GridDescriptions
import Lax610153Proofs.GridBlocks
import Lax610153Proofs.CellLinked

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open Lax610153.Dissection Lax610153.GridDescriptions

private theorem halo_axis {a b : ℤ} : block a b = Finset.Ico a (b+1) := by
  ext i
  rw [mem_block, Finset.mem_Ico]
  omega

private theorem halo_axis_point (n : ℕ) {a b : ℕ} (ab : a ≤ b) {i : ℤ}
    (hi : i ∈ block ((a:ℤ)*scale n-1) ((b:ℤ)*scale n)) :
    ∃ x : ℝ, x ∈ Set.Icc (a:ℝ) b ∧ x ∈ Set.Icc (coord n i) (coord n (i+1)) := by
  let A := (a:ℤ)*scale n
  let B := (b:ℤ)*scale n
  have bounds : A - 1 ≤ i ∧ i ≤ B := mem_block.mp hi
  have order : A ≤ B := mul_le_mul_of_nonneg_right (by exact_mod_cast ab) (scale_pos n).le
  let j := max A i
  have inRank : j ∈ Set.Icc A B := ⟨le_max_left _ _, max_le order bounds.2⟩
  have inCell : j ∈ Set.Icc i (i+1) :=
    ⟨le_max_right _ _, max_le (by omega) (by omega)⟩
  have mono := (coord_mono n).monotone
  refine ⟨coord n j, ?_, mono inCell.1, mono inCell.2⟩
  have low := mono inRank.1
  have high := mono inRank.2
  change coord n ((a:ℤ)*scale n) ≤ coord n j at low
  change coord n j ≤ coord n ((b:ℤ)*scale n) at high
  simpa only [Set.mem_Icc, coord_scaled, Int.cast_natCast] using (And.intro low high)

private theorem halo_interior (n : ℕ) (B : Box ℕ) (ok : proper B) :
    closed B ⊆ interior (mosaic (coord n) (coord n) (halo n B)) := by
  let a := (B.x.lo:ℤ)*scale n
  let b := (B.x.hi:ℤ)*scale n
  let c := (B.y.lo:ℤ)*scale n
  let d := (B.y.hi:ℤ)*scale n
  have ab : a < b := mul_lt_mul_of_pos_right (by exact_mod_cast ok.1) (scale_pos n)
  have cd : c < d := mul_lt_mul_of_pos_right (by exact_mod_cast ok.2) (scale_pos n)
  change closed B ⊆ interior (mosaic (coord n) (coord n)
    ((block (a-1) b).product (block (c-1) d)))
  rw [halo_axis, halo_axis, rectangle_mosaic (coord_mono n) (coord_mono n)
    (by omega : a-1 < b+1) (by omega : c-1 < d+1),
    boxSet, interior_prod_eq, interior_Icc, interior_Icc]
  have ha : coord n (a-1) < (B.x.lo:ℝ) := by
    simpa only [a, coord_scaled, Int.cast_natCast] using coord_mono n (by omega : a-1 < a)
  have hb : (B.x.hi:ℝ) < coord n (b+1) := by
    simpa only [b, coord_scaled, Int.cast_natCast] using coord_mono n (by omega : b < b+1)
  have hc : coord n (c-1) < (B.y.lo:ℝ) := by
    simpa only [c, coord_scaled, Int.cast_natCast] using coord_mono n (by omega : c-1 < c)
  have hd : (B.y.hi:ℝ) < coord n (d+1) := by
    simpa only [d, coord_scaled, Int.cast_natCast] using coord_mono n (by omega : d < d+1)
  intro z hz
  exact ⟨⟨ha.trans_le hz.1.1, hz.1.2.trans_lt hb⟩, ⟨hc.trans_le hz.2.1, hz.2.2.trans_lt hd⟩⟩

/-- Halo cells are exactly the cells required by strict containment of the
closed ranked rectangle. This includes cells incident at a corner alone. -/
theorem halo_iff (n : ℕ) (B : Box ℕ) (ok : proper B) (U : Finset Site) :
    halo n B ⊆ U ↔ closed B ⊆ interior (mosaic (coord n) (coord n) U) := by
  constructor
  · intro sub
    apply (halo_interior n B ok).trans (interior_mono ?_)
    intro z hz
    obtain ⟨p, hp, atCell⟩ := Set.mem_iUnion₂.mp hz
    exact Set.mem_iUnion₂.mpr ⟨p, sub hp, atCell⟩
  · intro sub p hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    obtain ⟨x, xBox, xCell⟩ := halo_axis_point n ok.1.le hx
    obtain ⟨y, yBox, yCell⟩ := halo_axis_point n ok.2.le hy
    have inRank : (x,y) ∈ closed B := ⟨xBox,yBox⟩
    have inCell : (x,y) ∈ boxSet (square (coord n) (coord n) p) := ⟨xCell,yCell⟩
    exact incident_occupied (coord_mono n) (coord_mono n) (sub inRank) inCell

/-- The executable containment filter agrees with the region specification. -/
theorem contained_eq {n : ℕ} (R : Fin n → Box ℕ) (ok : ∀ i, proper (R i)) (U : Finset Site) :
    contained R U = inside R (mosaic (coord n) (coord n) U) := by
  classical
  ext i
  simp only [contained, inside, Finset.mem_filter, Finset.mem_univ, true_and]
  exact halo_iff n (R i) (ok i) U

end Lax610153Proofs
