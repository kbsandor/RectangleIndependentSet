import Lax610153.Orders
import Lax610153Proofs.CornerOrder

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors
open Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders

theorem center_spec {M : Set Rod} {A : Set (Option ℕ)} {v : Bool} (has : HasAxis M A v) :
    axisOf M A v (center M A v) := by
  unfold center
  rw [dif_pos has]
  exact has.choose_spec

theorem direction_away {M : Set Rod} {A : Set (Option ℕ)} {p : Point} {v : Bool}
    (has : HasAxis M A v) : away (coord p v) (center M A v) (direction M A p v) := by
  by_cases side : center M A v ≤ coord p v
  · simp [direction, away, has, side]
  · have le := (lt_of_not_ge side).le
    simpa [direction, away, has, side] using le

theorem measure_step {M : Set Rod} {A : Set (Option ℕ)} {p q : Point} {v : Bool}
    (own : HasAxis M A (!v))
    (step : farther (coord p v) (coord q v) (direction M A p v))
    (other : HasAxis M A v → coord p (!v) = coord q (!v)) :
    measureAt M A p < measureAt M A q := by
  by_cases both : HasAxis M A v
  · have strict := away_increases (direction_away both) step
    have same := other both
    cases v
    · have axes : HasAxis M A true ∧ HasAxis M A false := ⟨own, both⟩
      change p.1 = q.1 at same
      change |p.2 - center M A false| < |q.2 - center M A false| at strict
      simp only [measureAt, if_pos axes, same]
      exact add_lt_add_right strict _
    · have axes : HasAxis M A true ∧ HasAxis M A false := ⟨both, own⟩
      change p.2 = q.2 at same
      change |p.1 - center M A true| < |q.1 - center M A true| at strict
      simp only [measureAt, if_pos axes, same]
      exact add_lt_add_left strict _
  · cases v
    · have missing : ¬(HasAxis M A true ∧ HasAxis M A false) := fun axes => both axes.2
      simp only [measureAt, if_neg missing, if_neg both]
      simpa [coord, direction, farther, both] using step
    · have missing : ¬(HasAxis M A true ∧ HasAxis M A false) := fun axes => both axes.1
      have present : HasAxis M A false := own
      simp only [measureAt, if_neg missing, if_pos present]
      simpa [coord, direction, farther, both] using step

end Lax610153Proofs
