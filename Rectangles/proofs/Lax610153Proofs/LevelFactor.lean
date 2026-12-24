import Lax610153Proofs.LinearMixed

namespace Lax610153Proofs
open Lax610153.RowAccounting
open Lax610153.Groups Lax610153.Spines Lax610153.Combs
open Lax610153.Predecessor Lax610153.Subdivision Lax610153.Refinement Lax610153.Transfer
open Lax610153.Update Lax610153.Versions Lax610153.MixedCost

/-- One geometric step and its mixed update have a common linear bound,
with the new spine count charged at the current level. -/
theorem level_factor (m s : ℕ) :
    let c := levelFactor m s ((base s)^m)
    1 ≤ c ∧
      ∀ {ι : Type} [DecidableEq ι] {B : Cell} {A T : Source B} {S : ι → Segment}
        {N : Layout B} {G : Lax610153.Children.Family A N}
        {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ} {q t : State ι} {d : ℕ}
        {r : Record A m s} {u : Record T m s},
        GeometricStep S t d G T H J K → Progress q t G H J K r u → ∀ z,
          previousSize T + u.D.ncard + nextSize r u z (links G).ncard (meetings G H).ncard ≤
            c * (previousSize A + r.D.ncard + z + T.M.ncard) := by
  intro _
  let c := updateFactor m s ((base s)^m)
  refine ⟨show 1 ≤ 57248 + c * 85872 by omega, ?_⟩
  intro ι _ B A T S N G H J K q t d r u step pr z
  let x := previousSize A + r.D.ncard + z + T.M.ncard
  have oldPanels : A.U.ncard ≤ previousSize A := by unfold previousSize; omega
  have newPanels : T.U.ncard ≤ previousSize T := by unfold previousSize; omega
  have geomCount := step.count
  have commonCount := pr.count
  have commonBound : previousSize T + u.D.ncard ≤ 57248 * x := by
    dsimp only [x]
    omega
  have mixedInput : z + (links G).ncard + (meetings G H).ncard + r.D.ncard + u.D.ncard +
      A.U.ncard + T.U.ncard ≤ 85872 * x := by
    dsimp only [x]
    omega
  have mixedBound : nextSize r u z (links G).ncard (meetings G H).ncard ≤ c * (85872 * x) :=
    (next_size_linear m s r u z (links G).ncard (meetings G H).ncard).trans (Nat.mul_le_mul_left c mixedInput)
  change previousSize T + u.D.ncard + nextSize r u z (links G).ncard (meetings G H).ncard ≤ _
  calc
    _ ≤ 57248 * x + c * (85872 * x) := Nat.add_le_add commonBound mixedBound
    _ = (57248 + c * 85872) * x := by ring

end Lax610153Proofs
