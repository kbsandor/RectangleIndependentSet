import Lax610153Proofs.PolyIter
import Lax610153Proofs.PolyBool

namespace Lax610153Proofs

open Lax610153.Computing Lax610153.CodeLength

variable {I : Type} {c : Ctx I} {m n : I → ℕ}

private theorem nat_iter (s : I → ℕ → ℕ) (count : Poly c n)
    (init : Poly c (fun i => s i 0)) {b : I → ℕ} (bound : Bdd c.base b)
    (bounded : ∀ i j, j ≤ n i → s i j ≤ b i)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ},
      Ext c d r → Poly d (fun j => s (r j) (u j)) → Poly d (fun j => s (r j) (u j + 1))) :
    Poly c (fun i => s i (n i)) := by
  refine poly_iter s count init ?_ (fun e _ _ old => step e old)
  obtain ⟨k,hk⟩ := bd_add (bd_mul (bd_const c 2) bound) (bd_const c 1)
  refine ⟨k,fun i j range => ?_⟩
  rw [len_nat]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (bounded i j range)) 1).trans (hk i)

theorem poly_add (h : Poly c m) (k : Poly c n) : Poly c (fun i => m i + n i) := by
  refine nat_iter (fun i j => m i+j) k h (bd_add (poly_nat_bound h) (poly_nat_bound k))
    (fun i j hj => Nat.add_le_add_left hj (m i)) ?_
  intro J d r u ext curr
  exact poly_next curr

theorem poly_sub (h : Poly c m) (k : Poly c n) : Poly c (fun i => m i - n i) := by
  refine nat_iter (fun i j => m i-j) k (poly_congr h (fun i => (Nat.sub_zero (m i)).symm))
    (poly_nat_bound h) (fun i j _ => Nat.sub_le (m i) j) ?_
  intro J d r u ext curr
  exact poly_congr (poly_pred curr) (fun j => Nat.sub_sub (m (r j)) (u j) 1)

theorem poly_mul (h : Poly c m) (k : Poly c n) : Poly c (fun i => m i * n i) := by
  refine nat_iter (fun i j => m i*j) k (poly_congr (poly_const c 0) (fun i => (Nat.mul_zero (m i)).symm))
    (bd_mul (poly_nat_bound h) (poly_nat_bound k)) (fun i j hj => Nat.mul_le_mul_left (m i) hj) ?_
  intro J d r u ext curr
  exact poly_congr (poly_add curr (poly_pull h ext)) (fun j => (Nat.mul_succ (m (r j)) (u j)).symm)

theorem poly_lt (h : Poly c m) (k : Poly c n) : Poly c (fun i => decide (m i < n i)) := by
  refine poly_congr (poly_ne_zero (poly_sub k h)) (fun i => ?_)
  by_cases lt : m i < n i
  · have nz : n i - m i ≠ 0 := by omega
    simp [lt,nz]
  · have zero : n i - m i = 0 := by omega
    simp [lt,zero]

theorem poly_le (h : Poly c m) (k : Poly c n) : Poly c (fun i => decide (m i ≤ n i)) := by
  refine poly_congr (poly_not (poly_lt k h)) (fun i => ?_)
  simp only [Nat.not_lt]

theorem poly_eq (h : Poly c m) (k : Poly c n) : Poly c (fun i => decide (m i = n i)) := by
  refine poly_congr (poly_and (poly_le h k) (poly_le k h)) (fun i => ?_)
  have same : (m i ≤ n i ∧ n i ≤ m i) ↔ m i = n i :=
    ⟨fun ⟨a,b⟩ => Nat.le_antisymm a b, fun eq => ⟨eq.le,eq.ge⟩⟩
  simp only [same]

theorem poly_min (h : Poly c m) (k : Poly c n) : Poly c (fun i => min (m i) (n i)) := by
  apply poly_congr (poly_if (poly_le h k) h k)
  intro i
  by_cases le : m i ≤ n i
  · rw [if_pos le,min_eq_left le]
  · rw [if_neg le,min_eq_right (Nat.le_of_not_ge le)]

theorem poly_max (h : Poly c m) (k : Poly c n) : Poly c (fun i => max (m i) (n i)) := by
  apply poly_congr (poly_if (poly_le h k) k h)
  intro i
  by_cases le : m i ≤ n i
  · rw [if_pos le,max_eq_right le]
  · rw [if_neg le,max_eq_left (Nat.le_of_not_ge le)]

theorem poly_pow (h : Poly c n) (k : ℕ) : Poly c (fun i => n i ^ k) := by
  induction k with
  | zero => exact poly_congr (poly_const c 1) (fun i => (Nat.pow_zero (n i)).symm)
  | succ k ih => exact poly_congr (poly_mul ih h) (fun i => (Nat.pow_succ (n i) k).symm)

end Lax610153Proofs
