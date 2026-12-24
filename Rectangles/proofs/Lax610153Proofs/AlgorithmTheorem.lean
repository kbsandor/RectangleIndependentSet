import Lax610153.Algorithm
import Lax610153Proofs.Enumeration
import Lax610153Proofs.WidthCorrect

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.Dissection Lax610153.GridDescriptions Lax610153.Tabulation
open Lax610153.Algorithm Lax610153.CappedWidth Lax263307.WeightedIndependentSet

variable {n : ℕ} (touch : Bool) (A : Fin n → Box ℚ) (v : Fin n → ℚ)

/-- Equality to the mathematical table entry point. This equation is
for reasoning only. The executable branch tests the capped width first. -/
theorem rectangles_eq (k : ℕ) :
    rectangles k touch A v =
      run (enumerate (rankBox touch A) (width k)) (width k) (graph (rankBox touch A)) v := by
  unfold rectangles
  rw [capped_width]
  by_cases small : n < width k
  · simp only [min_eq_left (show n+1 ≤ width k from small),Nat.lt_succ_self,
      run,small,if_true]
  · rw [min_eq_right (show width k ≤ n+1 by omega)]
    exact if_neg small

end Lax610153Proofs
