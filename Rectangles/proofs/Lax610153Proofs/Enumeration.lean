import Lax610153Proofs.SnapRegion
import Lax610153Proofs.RecoverCells
import Lax610153Proofs.Halo
import Lax610153Proofs.CodeCount
import Lax610153Proofs.CodeGrowth
import Lax610153Proofs.Contact
import Lax610153Proofs.MosaicContact

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.Dissection Lax610153.GridDescriptions

private theorem realized_description {n : ℕ} (R : Fin n → Box ℕ)
    (ok : ∀ i, proper (R i)) (D : Code) :
    ∃ P : Region, IsRegion P ∧ P ⊆ frame n ∧
      sides P = (describe R D).2 ∧ inside R P = (describe R D).1 := by
  have sub : decode n D ⊆ cells n := Finset.filter_subset _ _
  have inFrame := (mosaic_subset_iff (coord_mono n) (coord_mono n) _ _).mpr sub
  rw [frame_cells] at inFrame
  exact ⟨_,mosaic_region (coord_mono n) (coord_mono n) _,inFrame,
    (count_sides sub).symm,(contained_eq R ok (decode n D)).symm⟩

/-- Both directions of the table contract. Each row comes from a real region.
Conversely every eligible region is represented at exactly its original cost. -/
theorem enumerate_exact_of_ranked_proper {n : ℕ} (a : Bool) (B : Fin n → Box ℚ)
    (properR : ∀ i, proper (rankBox a B i)) {W : ℕ} (small : W ≤ n) :
    Enumerates (rankBox a B) W (frame n) (enumerate (rankBox a B) W) := by
  intro X j
  rw [enumerate, Finset.mem_biUnion]
  constructor
  · rintro ⟨d,hd,atD⟩
    obtain ⟨img,ne,eq⟩ := Finset.mem_filter.mp atD
    obtain ⟨D,_,pair⟩ := Finset.mem_image.mp img
    have witness := realized_description _ properR D
    rw [pair] at witness
    change j = d at eq
    exact ⟨ne,eq.le.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hd)),witness⟩
  · rintro ⟨ne,jW,P,reg,inF,side,ins⟩
    obtain ⟨U,sub,same,containedSame⟩ :=
      snap_region a B reg inF (side.le.trans (jW.trans small))
    have cost := (count_sides sub).trans (same.trans side)
    obtain ⟨alph,size⟩ := encode_bounds sub
    refine ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le jW),Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨encode n U,codes_complete alph (size.trans cost.le),?_⟩,ne,rfl⟩⟩
    unfold describe
    rw [decode_encode sub]
    exact Prod.ext ((contained_eq _ properR U).trans (containedSame.trans ins)) cost

theorem enumerate_exact {n : ℕ} (a : Bool) (B : Fin n → Box ℚ)
    (ok : ∀ i, proper (B i)) {W : ℕ} (small : W ≤ n) :
    Enumerates (rankBox a B) W (frame n) (enumerate (rankBox a B) W) :=
  enumerate_exact_of_ranked_proper a B (rank_proper a B ok) small

end Lax610153Proofs
