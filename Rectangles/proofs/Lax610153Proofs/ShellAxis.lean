import Lax610153.Ranking
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Lax610153Proofs
open Lax610153.Ranking

/-- Both sides move outward, with an index-dependent translation that
also separates the centers. -/
noncomputable def shellAxis {n : ℕ} (δ : ℝ) (i : Fin n) (I : Interval ℕ) : Interval ℝ :=
  ⟨(I.lo : ℝ) + ((i.val : ℝ) - 2*((n : ℝ)+1))*δ,
   (I.hi : ℝ) + ((i.val : ℝ) + 2*((n : ℝ)+1))*δ⟩

def shellCoords (J : Interval ℝ) : Set ℝ :=
  {J.lo, J.hi, (J.lo+J.hi)/2}

theorem shell_axis_inside {n : ℕ} {δ : ℝ} (pos : 0 < δ) (i : Fin n) (I : Interval ℕ) :
    (shellAxis δ i I).lo < (I.lo : ℝ) ∧ (I.hi : ℝ) < (shellAxis δ i I).hi := by
  have rank : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
  have size : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have idx : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have left : (i.val : ℝ) - 2*((n : ℝ)+1) < 0 := by linarith
  have right : 0 < (i.val : ℝ) + 2*((n : ℝ)+1) := by linarith
  exact ⟨add_lt_of_neg_right _ (mul_neg_of_neg_of_pos left pos),
    lt_add_of_pos_right _ (mul_pos right pos)⟩

/-- Each endpoint moves by less than the chosen margin. -/
theorem shell_axis_bound {n : ℕ} {δ : ℝ} (pos : 0 < δ) (i : Fin n) (I : Interval ℕ) :
    (I.lo : ℝ) - 4*((n : ℝ)+1)*δ < (shellAxis δ i I).lo ∧
      (shellAxis δ i I).hi < (I.hi : ℝ) + 4*((n : ℝ)+1)*δ := by
  have rank : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
  have size : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have idx : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have left : -4*((n : ℝ)+1) < (i.val : ℝ) - 2*((n : ℝ)+1) := by linarith
  have right : (i.val : ℝ) + 2*((n : ℝ)+1) < 4*((n : ℝ)+1) := by linarith
  refine ⟨?_, add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right right pos)⟩
  have lower : (I.lo : ℝ) + -4*((n : ℝ)+1)*δ < (shellAxis δ i I).lo :=
    add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right left pos)
  simpa only [neg_mul, ← sub_eq_add_neg] using lower

theorem shell_axis_gap {n : ℕ} {δ : ℝ} (pos : 0 < δ) (small : 16*((n : ℝ)+1)*δ < 1)
    (i j : Fin n) (I J : Interval ℕ) (gap : I.hi < J.lo) :
    (shellAxis δ i I).hi < (shellAxis δ j J).lo := by
  have integerGap : (I.hi : ℝ) + 1 ≤ (J.lo : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt gap)
  have room : (I.hi : ℝ) + 4*((n : ℝ)+1)*δ < (J.lo : ℝ) - 4*((n : ℝ)+1)*δ := by
    nlinarith only [integerGap, small]
  exact ((shell_axis_bound pos i I).2.trans room).trans (shell_axis_bound pos j J).1

private inductive ShellCoordinate where
  | lower
  | upper
  | middle

private def shellBase (I : Interval ℕ) : ShellCoordinate → ℕ
  | .lower => 2*I.lo
  | .upper => 2*I.hi
  | .middle => I.lo+I.hi

private noncomputable def shellOffset {n : ℕ} (i : Fin n) : ShellCoordinate → ℝ
  | .lower => (i.val : ℝ) - 2*((n : ℝ)+1)
  | .upper => (i.val : ℝ) + 2*((n : ℝ)+1)
  | .middle => (i.val : ℝ)

private theorem shell_coordinate {n : ℕ} {δ : ℝ} {i : Fin n} {I : Interval ℕ} {x : ℝ}
    (hx : x ∈ shellCoords (shellAxis δ i I)) :
    ∃ r : ShellCoordinate, x = (shellBase I r : ℝ)/2 + shellOffset i r*δ := by
  rcases (Set.mem_insert_iff.mp hx) with lo | tail
  · refine ⟨.lower, lo.trans ?_⟩
    simp only [shellAxis, shellBase, shellOffset, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rcases (Set.mem_insert_iff.mp tail) with hi | mid
  · refine ⟨.upper, hi.trans ?_⟩
    simp only [shellAxis, shellBase, shellOffset, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · refine ⟨.middle, (Set.mem_singleton_iff.mp mid).trans ?_⟩
    simp only [shellAxis, shellBase, shellOffset, Nat.cast_add]
    ring

private theorem shell_offset_bounds {n : ℕ} (i : Fin n) (r : ShellCoordinate) :
    -3*((n : ℝ)+1) < shellOffset i r ∧ shellOffset i r < 3*((n : ℝ)+1) := by
  have rank : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
  have size : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have idx : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  cases r <;> simp only [shellOffset] <;> constructor <;> linarith

private theorem shell_offset_index {n : ℕ} {i j : Fin n} {r t : ShellCoordinate}
    (eq : shellOffset i r = shellOffset j t) : i = j := by
  have ir : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
  have jr : (j.val : ℝ) < (n : ℝ) := by exact_mod_cast j.isLt
  have sz : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have ip : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have jp : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have eqRank : (i.val : ℝ) = (j.val : ℝ) := by
    cases r <;> cases t <;> simp only [shellOffset] at eq <;> linarith
  exact Fin.ext (by exact_mod_cast eqRank)

/-- Distinct shells have distinct side and center coordinates, including
when an original side and a center agree on the half-integer lattice. -/
theorem shell_axis_generic {n : ℕ} {δ : ℝ} (pos : 0 < δ) (small : 16*((n : ℝ)+1)*δ < 1)
    {i j : Fin n} (ne : i ≠ j) (I J : Interval ℕ) :
    Disjoint (shellCoords (shellAxis δ i I)) (shellCoords (shellAxis δ j J)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨r, eqI⟩ := shell_coordinate hx
  obtain ⟨t, eqJ⟩ := shell_coordinate hy
  let a := shellBase I r
  let b := shellBase J t
  let u := shellOffset i r
  let v := shellOffset j t
  have eq : (a : ℝ)/2 + u*δ = (b : ℝ)/2 + v*δ := eqI.symm.trans eqJ
  have uBound : -3*((n : ℝ)+1) < u ∧ u < 3*((n : ℝ)+1) := shell_offset_bounds i r
  have vBound : -3*((n : ℝ)+1) < v ∧ v < 3*((n : ℝ)+1) := shell_offset_bounds j t
  have low : -6*((n : ℝ)+1) < u-v := by linarith [uBound.1,vBound.2]
  have high : u-v < 6*((n : ℝ)+1) := by linarith [uBound.2,vBound.1]
  have lowScaled := mul_lt_mul_of_pos_right low pos
  have highScaled := mul_lt_mul_of_pos_right high pos
  have ab : (a : ℝ) < (b : ℝ)+1 := by nlinarith only [eq,lowScaled,small]
  have ba : (b : ℝ) < (a : ℝ)+1 := by nlinarith only [eq,highScaled,small]
  have a_lt : a < b+1 := by exact_mod_cast ab
  have b_lt : b < a+1 := by exact_mod_cast ba
  have baseEq : a = b := by omega
  rw [baseEq] at eq
  have sameOffset : u = v := mul_right_cancel₀ pos.ne' (add_left_cancel eq)
  exact ne (shell_offset_index sameOffset)

end Lax610153Proofs
