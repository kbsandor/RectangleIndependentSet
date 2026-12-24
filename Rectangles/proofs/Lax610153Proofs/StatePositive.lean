import Lax610153Proofs.CodeCount
import Lax610153Proofs.RecoverCells
import Lax610153Proofs.Finite

namespace Lax610153Proofs

open Lax610153.Ranking Lax610153.Definitions Lax610153.GridDescriptions Lax610153.DynamicProgram

private theorem halo_nonempty {n : ℕ} {B : Box ℕ} (ok : proper B) :
    (halo n B).Nonempty := by
  have hx : (B.x.lo : ℤ) * scale n ≤ (B.x.hi : ℤ) * scale n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ok.1.le) (scale_pos n).le
  have hy : (B.y.lo : ℤ) * scale n ≤ (B.y.hi : ℤ) * scale n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ok.2.le) (scale_pos n).le
  exact ⟨((B.x.lo : ℤ) * scale n, (B.y.lo : ℤ) * scale n),
    Finset.mem_product.mpr ⟨mem_block.mpr ⟨by omega,hx⟩,mem_block.mpr ⟨by omega,hy⟩⟩⟩

theorem states_positive {n : ℕ} (R : Fin n → Box ℕ) (ok : ∀ i, proper (R i)) (W : ℕ) :
    ∀ X ∈ states (enumerate R W), 0 < cost (enumerate R W) X := by
  intro X state
  obtain ⟨⟨j,hj⟩,nonempty⟩ := (mem_states (enumerate R W)).mp state
  have minEntry := ((cost_minimum (enumerate R W)) hj).1
  obtain ⟨d,_,atD⟩ := Finset.mem_biUnion.mp minEntry
  obtain ⟨C,_,describes⟩ := Finset.mem_image.mp (Finset.mem_filter.mp atD).1
  have Xeq : contained R (decode n C) = X := congrArg Prod.fst describes
  have costEq : Lax610153.GridDescriptions.count n (decode n C) = cost (enumerate R W) X :=
    congrArg Prod.snd describes
  have decCells : decode n C ⊆ cells n := Finset.filter_subset _ _
  apply Nat.pos_of_ne_zero
  intro zero
  have codeEmpty : encode n (decode n C) = ∅ := by
    apply Finset.card_eq_zero.mp
    have bound := (encode_bounds decCells).2
    rw [costEq,zero] at bound
    exact Nat.eq_zero_of_le_zero bound
  have decEmpty : decode n C = ∅ := by
    rw [← decode_encode decCells,codeEmpty]
    simp [decode]
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
  rw [← Xeq,decEmpty] at hi
  have sub : halo n (R i) ⊆ ∅ := (Finset.mem_filter.mp hi).2
  obtain ⟨p,hp⟩ := halo_nonempty (n := n) (ok i)
  exact Finset.notMem_empty p (sub hp)

end Lax610153Proofs
