import Lax610153Proofs.PolyTable
import Lax610153Proofs.PolyEnumerate
import Lax610153Proofs.SearchBound
import Lax610153Proofs.ExhaustiveTime
import Lax610153Proofs.ScaledCompose
import Lax610153.BinaryTime

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength

open Finset Lax610153.Definitions Lax610153.Ranking Lax610153.DynamicProgram
open Lax610153.Tabulation Lax263307.WeightedIndependentSet

variable {I : Type} {c : Ctx I} {n W : I → ℕ} {R : ∀ i, Fin (n i) → Box ℕ}
  {w : ∀ i, Fin (n i) → ℚ} {D : ∀ i, Descriptions (n i)}

open Lax610153.GridDescriptions

theorem poly_large_branch (pn : Poly c n) (pw : Poly c W) (pr : Access c R)
    (ok : ∀ i j, proper (R i j)) (large : ∀ i, 2 ≤ n i)
    (branch : ∀ i, W i ≤ n i)
    (capacity : ∀ i, n i ^ W i ≤ c.base i)
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Poly c (fun i => run (enumerate (R i) (W i)) (W i) (graph (R i)) (w i)) := by
  have size : Bdd c.base (fun i => n i ^ W i) :=
    ⟨1,fun i => by rw [pow_one]; exact capacity i⟩
  have pd := poly_enumerate (R:=R) pn pw pr large size
  refine poly_dp (R:=R) (w:=w) pn pd pw pr branch ⟨13,fun i => ?_⟩ cmp
  refine (candidates_bound (R i) (ok i) (large i) (W i) _ _).trans ?_
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (capacity i) _

open Lax610153.BinaryTime

theorem scans_pos (n W : ℕ) : 0 < scans n W := by
  unfold scans
  split <;> positivity

theorem ranked_time (pn : Poly c n) (pc : Poly c (fun i => min (n i+1) (W i)))
    (pr : Access c R) (ok : ∀ i j, proper (R i j)) (large : ∀ i, 2 ≤ W i)
    (capacity : ∀ i, W i ≤ n i → n i ^ W i ≤ c.base i)
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Scaled c (fun i => scans (n i) (W i))
      (fun i => run (enumerate (R i) (W i)) (W i) (graph (R i)) (w i)) := by
  have branch : Poly c (fun i => decide (n i < W i)) :=
    poly_decide (poly_lt pn pc) (fun i => by simp)
  refine scaled_cases (fun _ => scans_pos _ _) branch ?_ ?_
  · intro J d r h small
    have hr : Access d (fun j => R (r j)) := fun u x => pr (ext_trans h u) x
    have result := exhaustive_time (w:=fun j => w (r j)) (R:=fun j => R (r j))
      (poly_pull pn h) hr (fun u x y => cmp (ext_trans h u) x y)
    simp only [scans,run,small,if_true]
    exact result
  · intro J d r h g
    have le (j : J) := Nat.le_of_not_lt (g j)
    have pw : Poly d (fun j => W (r j)) :=
      poly_congr (poly_pull pc h) (fun j => min_eq_right (Nat.le_succ_of_le (le j)))
    have room (j : J) : n (r j) ^ W (r j) ≤ d.base j :=
      (capacity _ (le j)).trans_eq (h.same j).symm
    have result := poly_large_branch (R:=fun j => R (r j)) (w:=fun j => w (r j))
      (poly_pull pn h) pw (fun u x => pr (ext_trans h u) x)
      (fun j => ok (r j)) (fun j => (large _).trans (le j)) le room
      (fun u x y => cmp (ext_trans h u) x y)
    simpa only [Poly, Scaled, scans, g, if_false, one_mul] using result

end Lax610153Proofs
