import Lax610153.GridDescriptions
import Lax610153Proofs.RegionGrid

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridDescriptions

theorem mem_block {a b i : ℤ} : i ∈ block a b ↔ a ≤ i ∧ i ≤ b := by
  simp only [block,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨j,h,rfl⟩
    omega
  · intro h
    exact ⟨(i-a).toNat,by omega,by omega⟩

theorem block_eq (a b : ℤ) : block a b = Finset.Icc a b := by
  ext i; rw [mem_block,Finset.mem_Icc]

theorem block_ico (a b : ℤ) : block a (b-1) = Finset.Ico a b := by
  ext i; rw [mem_block,Finset.mem_Ico]; omega

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; omega

theorem coord_mono (n : ℕ) : StrictMono (coord n) := by
  intro i j h
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by exact_mod_cast scale_pos n)

@[simp] theorem coord_scaled (n : ℕ) (i : ℤ) : coord n (i*scale n) = i := by
  have pos : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  unfold coord
  rw [Int.cast_mul,mul_div_cancel_right₀ _ pos.ne']

theorem frame_cells (n : ℕ) : mosaic (coord n) (coord n) (cells n) = frame n := by
  have gap : lower n < upper n := by
    have pos := scale_pos n
    have nn : 0 ≤ upper n := by unfold upper; positivity
    unfold lower; omega
  unfold cells
  rw [block_ico,rectangle_mosaic (coord_mono n) (coord_mono n) gap gap]
  have lo : coord n (lower n) = -1 := by simpa [lower] using coord_scaled n (-1)
  simp [upper,boxSet,frame,lo]

end Lax610153Proofs
