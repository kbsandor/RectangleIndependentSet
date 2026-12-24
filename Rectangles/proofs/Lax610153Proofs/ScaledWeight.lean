import Lax610153Proofs.BinSums
import Lax610153Proofs.MagnitudeCompare
import Lax610153Proofs.RecordFields
import Lax610153Proofs.SetOps
import Lax610153Proofs.WeightedTheorem

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.Records
open Lax610153.Definitions Lax610153.WeightedAlgorithm Lax263307.WeightedIndependentSet

/-- Form the scaled integer by multiplying the numerator by all the
other denominators. This identity works for signed weights as well. -/
theorem integral_erase_den {n : ℕ} (w : Fin n → ℚ) (a : Fin n) :
    (integral w).get a =
      ((∏ j ∈ (Finset.univ : Finset (Fin n)).erase a, (w j).den : ℕ) : ℤ) * (w a).num := by
  let D : ℕ := ∏ j ∈ (Finset.univ : Finset (Fin n)).erase a, (w j).den
  have factor : D * (w a).den = commonDen w :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ a)
  have nz : ((w a).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (w a).den_ne_zero
  have cancel : ((w a).den : ℚ)*(w a) = ((w a).num : ℚ) := by
    calc
      _ = ((w a).den : ℚ)*(((w a).num : ℚ)/((w a).den : ℚ)) :=
        congrArg (((w a).den : ℚ)* ·) (Rat.num_div_den (w a)).symm
      _ = _ := by rw [mul_comm, div_mul_cancel₀ _ nz]
  have rational : (((integral w).get a : ℤ) : ℚ) = (((D : ℤ)*(w a).num : ℤ) : ℚ) := by
    change cleared w a = _
    rw [(clears_denominators w).2.2.1 a, ← factor, Nat.cast_mul, mul_assoc, cancel,
      Int.cast_mul, Int.cast_natCast]
  exact_mod_cast rational

/-- Compute one cleared nonnegative weight in binary by a product over
the other input indices. No division is needed in the machine program. -/
theorem poly_scaled {I : Type} {c : Ctx I} {n : I → ℕ}
    {w : ∀ i, Fin (n i) → ℚ} {a : ∀ i, Fin (n i)}
    (pn : Poly c n) (pw : Access c w) (hw : ∀ i j, 0 ≤ w i j) (pa : Poly c a) :
    Poly c (fun i => Bin.mk ((integral (w i)).get (a i)).natAbs) := by
  let others (i : I) := (Finset.univ : Finset (Fin (n i))).erase (a i)
  have ls : Poly c others := by
    refine poly_congr (poly_filter (tests_fin c n) (fun i j => j ≠ a i)
      (poly_univ pn) (fun e _ item => poly_not ((tests_fin c n) e item (poly_pull pa e)))) ?_
    intro i
    exact Finset.filter_ne' _ _
  have den := poly_bin_prod (fun i j => (w i j).den) ls
    (fun e _ item => poly_snd (poly_snd (poly_rat_fields (pw e item))))
  have num := poly_fst (poly_snd (poly_rat_fields (pw (ext_refl c) pa)))
  refine poly_congr (poly_bin_mul den num) ?_
  intro i
  let D : ℕ := ∏ j ∈ others i, (w i j).den
  let p : ℤ := (w i (a i)).num
  have p_nonneg : 0 ≤ p := Rat.num_nonneg.mpr (hw i (a i))
  have scaled : (integral (w i)).get (a i) = (D : ℤ)*p := integral_erase_den (w i) (a i)
  have scaled_nonneg : 0 ≤ (integral (w i)).get (a i) := by
    rw [scaled]
    exact mul_nonneg (Int.natCast_nonneg D) p_nonneg
  change Bin.mk (D*p.natAbs) = Bin.mk ((integral (w i)).get (a i)).natAbs
  congr 1
  apply Int.ofNat.inj
  change ((D*p.natAbs : ℕ) : ℤ) = (((integral (w i)).get (a i)).natAbs : ℤ)
  rw [Nat.cast_mul, Int.natAbs_of_nonneg p_nonneg, Int.natAbs_of_nonneg scaled_nonneg, scaled]

theorem poly_scaled_access {I : Type} {c : Ctx I} {n : I → ℕ}
    {w : ∀ i, Fin (n i) → ℚ} (pn : Poly c n) (pw : Access c w)
    (hw : ∀ i j, 0 ≤ w i j) :
    Access c (fun i j => Bin.mk ((integral (w i)).get j).natAbs) := by
  intro J d r x ext a
  exact poly_scaled (w := fun j => w (r j)) (poly_pull pn ext)
    (fun e item => pw (ext_trans ext e) item) (fun j => hw (r j)) a

private theorem cleared_sum_mag {n : ℕ} {v : Fin n → ℚ} (hv : ∀ j, 0 ≤ v j)
    (S : Family n) :
    ((∑ j ∈ S, ((integral v).get j).natAbs : ℕ) : ℚ) = weight (cleared v) S := by
  change ((∑ j ∈ S, ((integral v).get j).natAbs : ℕ) : ℚ) = ∑ j ∈ S, cleared v j
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have nonneg : 0 ≤ cleared v j := by
    rw [(clears_denominators v).2.2.1 j]
    exact mul_nonneg (Nat.cast_nonneg _) (hv j)
  change (0 : ℚ) ≤ (((integral v).get j : ℤ) : ℚ) at nonneg
  have int_nonneg : 0 ≤ (integral v).get j := by exact_mod_cast nonneg
  change (((integral v).get j).natAbs : ℚ) = (((integral v).get j : ℤ) : ℚ)
  simpa only [Int.cast_natCast] using
    congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg int_nonneg)

/-- Compare the cleared weights of two families through binary sums. -/
theorem poly_weight_lt {I : Type} {c : Ctx I} {n : I → ℕ}
    {v : ∀ i, Fin (n i) → ℚ} {a b : ∀ i, Family (n i)}
    (pv : Access c (fun i j => Bin.mk ((integral (v i)).get j).natAbs))
    (hv : ∀ i j, 0 ≤ v i j) (pa : Poly c a) (pb : Poly c b) :
    Poly c (fun i => decide (weight (cleared (v i)) (a i) < weight (cleared (v i)) (b i))) := by
  let f (i : I) (j : Fin (n i)) := ((integral (v i)).get j).natAbs
  have left := poly_bin_sum f pa (fun e _ item => pv e item)
  have right := poly_bin_sum f pb (fun e _ item => pv e item)
  apply poly_decide (poly_bin_lt left right)
  intro i
  rw [← cleared_sum_mag (hv i) (a i), ← cleared_sum_mag (hv i) (b i)]
  exact_mod_cast (Iff.rfl :
    (∑ j ∈ a i, f i j) < (∑ j ∈ b i, f i j) ↔ (∑ j ∈ a i, f i j) < (∑ j ∈ b i, f i j))

end Lax610153Proofs
