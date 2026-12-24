import Lax610153.WeightedAlgorithm
import Lax610153Proofs.WeightScale

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.WeightedAlgorithm Lax610153.Algorithm
open Lax610153.Dissection Lax263307.WeightedIndependentSet

variable {n : ℕ} (v : Fin n → ℚ)

theorem clears_denominators :
    0 < commonDen v ∧ commonDen v ≤ 2^(∑ i, ((v i).den.log2+1)) ∧
    (∀ i, cleared v i = (commonDen v : ℚ) * v i) ∧
    ∀ S : Family n,
      (∑ i ∈ S, (integral v).get i).natAbs ≤
        S.card * 2^(∑ i, ((v i).den.log2+1 + ((v i).num.natAbs.log2+1))) := by
  obtain ⟨M,w,rfl,pos,size,scale,all⟩ := weight_scale v
  have eq (i : Fin n) : (integral v).get i = w i := by
    change (integral v)[i.val] = w i
    unfold integral commonDen
    rw [Vector.getElem_ofFn]
    exact (congrArg Rat.num (scale i)).trans (Rat.num_intCast _)
  refine ⟨pos,size,fun i => ?_,fun S => ?_⟩
  · change ((integral v).get i : ℚ) = _
    rw [eq]
    exact (scale i).symm
  · simp only [eq]
    exact (all S).2

variable (touch : Bool) (B : Fin n → Box ℚ)

end Lax610153Proofs
