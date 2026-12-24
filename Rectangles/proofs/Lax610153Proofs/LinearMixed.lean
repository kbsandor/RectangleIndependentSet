import Lax610153.RowAccounting

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor
open Lax610153.Versions (Record base)
open Lax610153.StripBounds Lax610153.CycleCosts Lax610153.CycleOutput Lax610153.MixedCost

open Lax610153.RowAccounting

private theorem chart_size_le {B : Cell} {A : Source B} {m s : ℕ} (r : Record A m s)
    {n c x : ℕ} (cost : n ≤ c * x) (cells : r.D.ncard ≤ x) (panels : A.U.ncard ≤ x) :
    chartSize r n ≤ chartCoefficient c * x := by
  unfold chartSize chartCoefficient
  calc
    _ ≤ 24 * (c * x + 2 * x) + 6 * x := by gcongr
    _ = _ := by ring

/-- The coefficient depends only on the number of versions and the block
length. The remaining quantities enter through their sum. -/
theorem next_size_linear (m s : ℕ) :
    let c := updateFactor m s ((base s)^m)
    ∀ {B : Cell} {A T : Source B} (r : Record A m s) (u : Record T m s) (z a e : ℕ),
      nextSize r u z a e ≤ c * (z + a + e + r.D.ncard + u.D.ncard + A.U.ncard + T.U.ncard) := by
  let k := (base s) ^ m
  let divisionCoefficient := 6 * (k + (12 + 3)) + 1
  let sourceCoefficient := chartCoefficient (1 + divisionCoefficient * (2 * k))
  let rowsCoefficient := (k + 1) ^ 2 * chartCoefficient (1 + sourceCoefficient + 1)
  let insertionCoefficient := 2 * (chartCoefficient 2 + (24 * (m * rowsCoefficient) + 6))
  let overlayCoefficient :=
    chartCoefficient (2 * rowsCoefficient + insertionCoefficient) + chartCoefficient insertionCoefficient
  let bankCoefficient := 2 * (overlayCoefficient + 2 * ((k + 2) * overlayCoefficient))
  let cycleCoefficient := (2 * s * (k + 1) + 1) * bankCoefficient * (s * (k + 1))
  let formalCoefficient := 2 * rowsCoefficient +
    2 * (chartCoefficient insertionCoefficient + 4 * (4 * s * (k + 1) + 2) * bankCoefficient)
  let residualCoefficient := 48 * (formalCoefficient + 2 * cycleCoefficient + 2) + 24
  let pathCoefficient :=
    (base s * (k + 1) + 1) ^ 2 * (24 * (residualCoefficient + 2 * cycleCoefficient + 2) + 12)
  intro _ B A T r u z a e
  let x := z + a + e + r.D.ncard + u.D.ncard + A.U.ncard + T.U.ncard
  have zLe : z ≤ x := by dsimp only [x]; omega
  have aLe : a ≤ x := by dsimp only [x]; omega
  have eLe : e ≤ x := by dsimp only [x]; omega
  have oldCells : r.D.ncard ≤ x := by dsimp only [x]; omega
  have newCells : u.D.ncard ≤ x := by dsimp only [x]; omega
  have oldPanels : A.U.ncard ≤ x := by dsimp only [x]; omega
  have newPanels : T.U.ncard ≤ x := by dsimp only [x]; omega
  have divisionBound : divisions r z a ≤ divisionCoefficient * x := by
    unfold divisions divisionCoefficient
    change 6 * (z * k + (12 * a + 3 * A.U.ncard)) + z ≤ _
    calc
      _ ≤ 6 * (x * k + (12 * x + 3 * x)) + x := by gcongr
      _ = _ := by ring
  have sourceBound : chartSize r (z + divisions r z a * (2 * k)) ≤ sourceCoefficient * x := by
    apply chart_size_le _ _ oldCells oldPanels
    calc
      _ ≤ x + divisionCoefficient * x * (2 * k) := by gcongr
      _ = _ := by ring
  let t := pathRows r u z a
  have rowsBound : t ≤ rowsCoefficient * x := by
    change (k + 1) ^ 2 * chartSize u (a + chartSize r (z + divisions r z a * (2 * k)) + a) ≤ _
    have bound : chartSize u (a + chartSize r (z + divisions r z a * (2 * k)) + a) ≤
        chartCoefficient (1 + sourceCoefficient + 1) * x := by
      apply chart_size_le _ _ newCells newPanels
      calc
        _ ≤ x + sourceCoefficient * x + x := by gcongr
        _ = _ := by ring
    calc
      _ ≤ (k + 1) ^ 2 * (chartCoefficient (1 + sourceCoefficient + 1) * x) :=
        Nat.mul_le_mul_left _ bound
      _ = _ := by unfold rowsCoefficient; ring
  let b := 2 * (chartSize u (2 * e) + (24 * (m * t) + 6 * T.U.ncard))
  have insertionBound : b ≤ insertionCoefficient * x := by
    have meetBound : chartSize u (2 * e) ≤ chartCoefficient 2 * x :=
      chart_size_le u (Nat.mul_le_mul_left 2 eLe) newCells newPanels
    calc
      b ≤ 2 * (chartCoefficient 2 * x + (24 * (m * (rowsCoefficient * x)) + 6 * x)) := by
        dsimp only [b]
        gcongr
      _ = _ := by unfold insertionCoefficient; ring
  let y := chartSize u (2 * t + b) + chartSize u b
  have firstChart : chartSize u (2 * t + b) ≤
      chartCoefficient (2 * rowsCoefficient + insertionCoefficient) * x := by
    apply chart_size_le _ _ newCells newPanels
    calc
      _ ≤ 2 * (rowsCoefficient * x) + insertionCoefficient * x := by gcongr
      _ = _ := by ring
  have secondChart : chartSize u b ≤ chartCoefficient insertionCoefficient * x :=
    chart_size_le u insertionBound newCells newPanels
  have overlayBound : y ≤ overlayCoefficient * x :=
    (Nat.add_le_add firstChart secondChart).trans_eq (by unfold overlayCoefficient; ring)
  have bankBound : 2 * (y + 2 * ((k + 2) * y)) ≤ bankCoefficient * x := by
    calc
      _ ≤ 2 * (overlayCoefficient * x + 2 * ((k + 2) * (overlayCoefficient * x))) := by gcongr
      _ = _ := by unfold bankCoefficient; ring
  have cycleBound : cycleCost s k y ((k + 2) * y) ≤ cycleCoefficient * x := by
    unfold cycleCost
    calc
      _ ≤ (2 * s * (k + 1) + 1) * (bankCoefficient * x) * (s * (k + 1)) := by gcongr
      _ = _ := by unfold cycleCoefficient; ring
  have formalBound : formalCost u k (2 * t) b y ((k + 2) * y) ≤ formalCoefficient * x := by
    unfold formalCost
    calc
      _ ≤ 2 * (rowsCoefficient * x) +
          2 * (chartCoefficient insertionCoefficient * x + 4 * (4 * s * (k + 1) + 2) *
            (bankCoefficient * x)) := by gcongr
      _ = _ := by unfold formalCoefficient; ring
  have residualBound : residualCost u k (2 * t) b y ((k + 2) * y) ≤ residualCoefficient * x := by
    unfold residualCost
    calc
      _ ≤ 48 * (formalCoefficient * x + 2 * (cycleCoefficient * x) + 2 * x) + 24 * x := by gcongr
      _ = _ := by unfold residualCoefficient; ring
  have pathBound : pathCost u k (2 * t) b y ((k + 2) * y) ≤ pathCoefficient * x := by
    unfold pathCost
    calc
      _ ≤ (base s * (k + 1) + 1) ^ 2 *
          (24 * (residualCoefficient * x + 2 * (cycleCoefficient * x) + 2 * x) + 12 * x) := by gcongr
      _ = _ := by unfold pathCoefficient; ring
  change cycleCost s k y ((k + 2) * y) + 2 * pathCost u k (2 * t) b y ((k + 2) * y) +
    divisions r z a ≤ (cycleCoefficient + 2 * pathCoefficient + divisionCoefficient) * x
  calc
    _ ≤ cycleCoefficient * x + 2 * (pathCoefficient * x) + divisionCoefficient * x := by gcongr
    _ = _ := by ring

end Lax610153Proofs
