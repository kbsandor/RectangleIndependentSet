import Lax610153Proofs.RecordFields
import Lax610153Proofs.MagnitudeCompare
import Lax610153Proofs.MagnitudeMultiply
import Mathlib.Algebra.Order.Field.Rat

namespace Lax610153Proofs

open Lax610153.Computing Lax610153.Records

variable {I : Type} {c : Ctx I} {x y : I → ℚ}

theorem poly_rat_sign (h : Poly c x) : Poly c (fun i => decide ((x i).num < 0)) :=
  poly_fst (poly_rat_fields h)

theorem poly_rat_num_abs (h : Poly c x) : Poly c (fun i => Bin.mk (x i).num.natAbs) :=
  poly_fst (poly_snd (poly_rat_fields h))

theorem poly_rat_den (h : Poly c x) : Poly c (fun i => Bin.mk (x i).den) :=
  poly_snd (poly_snd (poly_rat_fields h))

theorem poly_rat_const (c : Ctx I) (v : ℚ) : Poly c (fun _ => v) :=
  poly_change (poly_pair (poly_bool c (decide (v.num < 0)))
    (poly_pair (poly_bin_const c v.num.natAbs) (poly_bin_const c v.den))) (fun _ _ rep => rep)

private theorem rat_signed_compare (x y : ℚ) :
    (x < y) ↔
      if x.num < 0 then
        if y.num < 0 then y.num.natAbs*x.den < x.num.natAbs*y.den else True
      else if y.num < 0 then False else x.num.natAbs*y.den < y.num.natAbs*x.den := by
  rw [Rat.lt_iff]
  have xd : (0:ℤ) < x.den := by exact_mod_cast x.den_pos
  have yd : (0:ℤ) < y.den := by exact_mod_cast y.den_pos
  by_cases nx : x.num < 0 <;> by_cases ny : y.num < 0
  · simp only [if_pos nx, if_pos ny]
    have ax := Int.eq_neg_natAbs_of_nonpos nx.le
    have ay := Int.eq_neg_natAbs_of_nonpos ny.le
    conv => lhs; rw [ax,ay,neg_mul,neg_mul,neg_lt_neg_iff]
    exact_mod_cast (Iff.rfl :
      ((y.num.natAbs:ℤ) * x.den < (x.num.natAbs:ℤ) * y.den) ↔
      ((y.num.natAbs:ℤ) * x.den < (x.num.natAbs:ℤ) * y.den))
  · simp only [if_pos nx, if_neg ny, iff_true]
    exact (mul_neg_of_neg_of_pos nx yd).trans_le (mul_nonneg (le_of_not_gt ny) xd.le)
  · simp only [if_neg nx, if_pos ny, iff_false]
    exact not_lt_of_ge
      ((mul_neg_of_neg_of_pos ny xd).le.trans (mul_nonneg (le_of_not_gt nx) yd.le))
  · simp only [if_neg nx, if_neg ny]
    have ax := Int.eq_natAbs_of_nonneg (le_of_not_gt nx)
    have ay := Int.eq_natAbs_of_nonneg (le_of_not_gt ny)
    conv => lhs; rw [ax,ay]
    exact_mod_cast (Iff.rfl :
      ((x.num.natAbs:ℤ) * y.den < (y.num.natAbs:ℤ) * x.den) ↔
      ((x.num.natAbs:ℤ) * y.den < (y.num.natAbs:ℤ) * x.den))

/-- Compare rationals using their signs and the two exact binary cross-products. -/
theorem poly_rat_lt (h : Poly c x) (k : Poly c y) :
    Poly c (fun i => decide (x i < y i)) := by
  have left := poly_bin_mul (poly_rat_num_abs h) (poly_rat_den k)
  have right := poly_bin_mul (poly_rat_num_abs k) (poly_rat_den h)
  have samePos := poly_bin_lt left right
  have sameNeg := poly_bin_lt right left
  have posCase := poly_if (poly_rat_sign k) (poly_bool c false) samePos
  have negCase := poly_if (poly_rat_sign k) sameNeg (poly_bool c true)
  refine poly_congr (poly_if (poly_rat_sign h) negCase posCase) ?_
  intro i
  have test := rat_signed_compare (x i) (y i)
  by_cases sx : (x i).num < 0 <;> by_cases sy : (y i).num < 0 <;>
    simp only [sx, sy, if_true, if_false] at test ⊢
  · rw [decide_eq_decide]
    exact test.symm
  · exact (decide_eq_true (test.mpr trivial)).symm
  · exact (decide_eq_false (fun h => test.mp h)).symm
  · rw [decide_eq_decide]
    exact test.symm

theorem poly_rat_le (h : Poly c x) (k : Poly c y) :
    Poly c (fun i => decide (x i ≤ y i)) := by
  simpa only [not_lt] using poly_not (poly_rat_lt k h)

theorem poly_rat_eq (h : Poly c x) (k : Poly c y) :
    Poly c (fun i => decide (x i = y i)) := by
  refine poly_congr (poly_and (poly_rat_le h k) (poly_rat_le k h)) ?_
  intro i
  rw [decide_eq_decide]
  exact le_antisymm_iff.symm

end Lax610153Proofs
