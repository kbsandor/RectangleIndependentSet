import Lax610153.Signed
import Lax610153Proofs.PolyNat
import Mathlib.Tactic.Ring

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength Lax610153.Signed

instance : Sized ℤ where
  exact_size v _ h := data_size (A := Bool × ℕ) (show Rep (signed v) _ from h)

theorem len_int (v : ℤ) : len v ≤ 2*v.natAbs+5 := by
  change 1 + size (flag (decide (v < 0))) + (2*v.natAbs+1) ≤ _
  have h := flag_size (decide (v < 0))
  omega

variable {I : Type} {c : Ctx I} {x y : I → ℤ} {m n : I → ℕ}

private theorem poly_signed (h : Poly c x) : Poly c (fun i => signed (x i)) :=
  poly_change h (fun _ _ rep => rep)

private theorem poly_from_signed (h : Poly c (fun i => signed (x i))) : Poly c x :=
  poly_change h (fun _ _ rep => rep)

theorem poly_int_negative (h : Poly c x) : Poly c (fun i => decide (x i < 0)) :=
  poly_fst (poly_signed h)

theorem poly_int_natAbs (h : Poly c x) : Poly c (fun i => (x i).natAbs) :=
  poly_snd (poly_signed h)

theorem poly_int_toNat (h : Poly c x) : Poly c (fun i => (x i).toNat) := by
  refine poly_congr (poly_if (poly_int_negative h) (poly_const c 0) (poly_int_natAbs h)) ?_
  intro i
  split <;> omega

private theorem poly_negpart (h : Poly c x) : Poly c (fun i => (-x i).toNat) := by
  refine poly_congr (poly_if (poly_int_negative h) (poly_int_natAbs h) (poly_const c 0)) ?_
  intro i
  split <;> omega

theorem poly_int (h : Poly c n) : Poly c (fun i => (n i : ℤ)) := by
  apply poly_from_signed
  refine poly_congr (poly_pair (poly_bool c false) h) ?_
  intro i
  simp [signed]

theorem poly_int_const (c : Ctx I) (v : ℤ) : Poly c (fun _ => v) :=
  poly_from_signed (poly_pair (poly_bool c (decide (v < 0))) (poly_const c v.natAbs))

private theorem poly_diff (h : Poly c m) (k : Poly c n) : Poly c (fun i => (m i : ℤ)-(n i : ℤ)) := by
  have lt := poly_lt h k
  apply poly_from_signed
  refine poly_congr (poly_pair lt (poly_if lt (poly_sub k h) (poly_sub h k))) ?_
  intro i
  have sign : m i < n i ↔ (m i : ℤ)-(n i : ℤ) < 0 := by omega
  unfold signed
  apply Prod.ext
  · simp only [sign]
  · dsimp only
    split <;> omega

theorem poly_int_add (h : Poly c x) (k : Poly c y) : Poly c (fun i => x i + y i) := by
  refine poly_congr (poly_diff (poly_add (poly_int_toNat h) (poly_int_toNat k))
    (poly_add (poly_negpart h) (poly_negpart k))) ?_
  intro i
  simp only [Int.natCast_add]
  omega

theorem poly_int_neg (h : Poly c x) : Poly c (fun i => -x i) := by
  exact poly_congr (poly_diff (poly_negpart h) (poly_int_toNat h)) (fun i => by omega)

theorem poly_int_sub (h : Poly c x) (k : Poly c y) : Poly c (fun i => x i - y i) :=
  poly_congr (poly_int_add h (poly_int_neg k)) (fun _ => (sub_eq_add_neg _ _).symm)

theorem poly_int_mul (h : Poly c x) (k : Poly c y) : Poly c (fun i => x i * y i) := by
  have xp := poly_int_toNat h
  have xn := poly_negpart h
  have yp := poly_int_toNat k
  have yn := poly_negpart k
  refine poly_congr (poly_diff (poly_add (poly_mul xp yp) (poly_mul xn yn))
    (poly_add (poly_mul xp yn) (poly_mul xn yp))) ?_
  intro i
  simp only [Int.natCast_add,Int.natCast_mul]
  calc
    _ = ((x i).toNat - ((-x i).toNat : ℤ)) * ((y i).toNat - ((-y i).toNat : ℤ)) := by ring
    _ = x i * y i := by
      congr 1 <;> omega

theorem poly_int_lt (h : Poly c x) (k : Poly c y) : Poly c (fun i => decide (x i < y i)) := by
  refine poly_congr (poly_lt (poly_add (poly_int_toNat h) (poly_negpart k))
    (poly_add (poly_int_toNat k) (poly_negpart h))) ?_
  intro i
  have compare : (x i).toNat + (-y i).toNat < (y i).toNat + (-x i).toNat ↔ x i < y i := by
    omega
  simp only [compare]

theorem poly_int_le (h : Poly c x) (k : Poly c y) : Poly c (fun i => decide (x i ≤ y i)) :=
  poly_congr (poly_not (poly_int_lt k h)) (fun _ => by simp only [not_lt])

theorem poly_int_eq (h : Poly c x) (k : Poly c y) : Poly c (fun i => decide (x i = y i)) := by
  refine poly_congr (poly_and (poly_int_le h k) (poly_int_le k h)) ?_
  intro i
  have compare : (x i ≤ y i ∧ y i ≤ x i) ↔ x i = y i := le_antisymm_iff.symm
  simp only [compare]

end Lax610153Proofs
