import Lax610153.MixedCost
import Mathlib.Tactic.GCongr

open scoped BigOperators

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor Lax610153.Strips
open Lax610153.Versions (Record base)
open Lax610153.CycleCosts Lax610153.CycleOutput Lax610153.StripBounds Lax610153.MixedCost

theorem repack_bound {B : Cell} {A T : Source B} {m s : ℕ}
    (r : Record A m s) (u : Record T m s) (a e z : ℕ) (W : Fin m → Set Strip)
    (price : ∀ v, (locations (W v)).ncard ≤ pathRows r u z a) (v : Fin m) (y l : ℕ) :
    let t := (locations (W v)).ncard
    let k := (base s)^m
    let b := newSize u e W
    y ≤ chartSize u (2*t+b) + chartSize u b →
    l ≤ (k+2)*y →
    cycleCost s k y l + 2*pathCost u k (2*t) b y l + divisions r z a ≤
      nextSize r u z a e := by
  intro t k b hy hl
  let rowBudget := pathRows r u z a
  let newBudget := 2 * (chartSize u (2*e) + (24*(m*rowBudget) + 6*T.U.ncard))
  let chartBudget := chartSize u (2*rowBudget+newBudget) + chartSize u newBudget
  have leRows : t ≤ rowBudget := price v
  have leTotal : rowsOf W ≤ m * rowBudget := by
    unfold rowsOf
    calc
      _ ≤ ∑ w : Fin m, rowBudget := Finset.sum_le_sum fun w _ => price w
      _ = m * rowBudget := by simp
  have leNew : b ≤ newBudget := by
    change 2 * (chartSize u (2*e) + (24*rowsOf W + 6*T.U.ncard)) ≤
      2 * (chartSize u (2*e) + (24*(m*rowBudget) + 6*T.U.ncard))
    gcongr
  have leChart : y ≤ chartBudget := hy.trans (by
    dsimp only [chartBudget]
    unfold chartSize
    gcongr)
  have leLong : l ≤ (k+2)*chartBudget :=
    hl.trans (Nat.mul_le_mul_left _ leChart)
  change cycleCost s k y l + 2*pathCost u k (2*t) b y l + divisions r z a ≤
    cycleCost s k chartBudget ((k+2)*chartBudget) +
      2*pathCost u k (2*rowBudget) newBudget chartBudget ((k+2)*chartBudget) + divisions r z a
  simp only [cycleCost, pathCost, residualCost, formalCost, chartSize]
  gcongr

end Lax610153Proofs
