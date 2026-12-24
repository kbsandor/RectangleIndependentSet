import Lax610153Proofs.AlgorithmTheorem
import Lax610153Proofs.GenerateGrowth
import Lax610153Proofs.ChildCalls
import Lax610153Proofs.ListingCalls
import Lax610153Proofs.LayerCalls
import Lax610153Proofs.CountErasure

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridDescriptions Lax610153.Tabulation Lax610153.DynamicProgram
open Lax610153.CappedWidth Lax610153.Algorithm Lax610153.Dissection
open Lax610153.SearchCounts

/-- Bound the distinct candidates, including those later rejected for
incompatibility. The proof does not assume a bound on recursion depth. -/
theorem candidates_bound {n : ℕ} (R : Fin n → Box ℕ) (ok : ∀ i, proper (R i))
    (large : 2 ≤ n) (W d B : ℕ) :
    (generate (enumerate R W) d B).card ≤ n^(13*B) := by
  have size (j : ℕ) := states_growth R large W j
  simp only [pow_mul] at size
  have pos : 1 ≤ n^12 := Nat.one_le_pow _ _ (by omega)
  exact (generate_growth _ _ (states_positive R ok W) size
    (composition_bound _ pos) d B).trans (transitions_power large B)

/-- Bounds the generator calls and tests of the search tree, before
identical outputs are merged. Does not count primitive instructions. -/
theorem search_calls {n : ℕ} (large : 2 ≤ n) (v : Fin n → ℚ) (k : ℕ)
    (touch : Bool) (B : Fin n → Box ℚ) (ok : ∀ i, proper (B i)) :
    (search v k touch B).2 ≤
      if n < width k then 2^n else 4*n^(26*width k) := by
  let R := rankBox touch B
  let W := width k
  let D := enumerate R W
  have properR := rank_proper touch B ok
  unfold search
  rw [capped_width]
  by_cases small : n < width k
  · simp only [min_eq_left (show n+1 ≤ width k from small),Nat.lt_succ_self,small,if_true,
      Finset.card_powerset, Finset.card_univ, Fintype.card_fin, le_refl]
  rw [min_eq_right (show width k ≤ n+1 by omega)]
  simp only [small, if_false]
  rw [listing_eq]
  let a := n^(13*W)
  have ae : n^(26*W) = a*a := by
    unfold a
    rw [← pow_add]
    congr 1
    omega
  have pa : 1 ≤ a := Nat.one_le_pow _ _ (by omega)
  have units : a ≤ a*a := Nat.le_mul_of_pos_left _ pa
  have enum : (listing R W).2 ≤ 2*a := listing_calls R large W
  have size : (states D).card ≤ a := all_states_growth R large W
  have gen : (childTree D (states D).card W).2 ≤ a :=
    child_calls R properR large W _ W
  have rows : (layers D W (graph R) v (n-1)).2 ≤ a*a :=
    (layer_calls _ _ _ _ _).trans (Nat.mul_le_mul size gen)
  change (listing R W).2 + (layers D W (graph R) v (n-1)).2 +
    (childTree D (states D).card W).2 ≤ 4*n^(26*W)
  rw [ae]
  exact (Nat.add_le_add (Nat.add_le_add enum rows) gen).trans (by omega)

/-- One expression covering both branches. The exponent here is a
bound for the specified events only. -/
theorem search_bound {n : ℕ} (large : 2 ≤ n) (v : Fin n → ℚ) (k : ℕ)
    (touch : Bool) (B : Fin n → Box ℚ) (ok : ∀ i, proper (B i)) :
    (search v k touch B).2 ≤ 4*n^(26*width k) := by
  refine (search_calls large v k touch B ok).trans ?_
  split
  · rename_i lt
    exact (Nat.pow_le_pow_left large n).trans
      ((Nat.pow_le_pow_right (by omega : 0 < n) (by omega : n ≤ 26*width k)).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
  · exact le_rfl

end Lax610153Proofs
