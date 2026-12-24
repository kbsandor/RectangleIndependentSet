import Lax610153Proofs.Loss
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# The scale potential and loss absorption

The inputs are the three counting inequalities in revised TeX lines 974–978.
The arithmetic applies independently of how the geometric counts are obtained.
-/

namespace Lax610153Proofs

open Finset

/-- Index `i` stores the potential of manuscript scale `i+1`. -/
def scale_potential (L : ℕ) (Q A U : ℕ → ℕ) (i : ℕ) : ℕ :=
  Q (i + 1) + A (i + 1) + L * U i

/-- The transition charges only the predecessor's strip size and corner count.
Its preceding prefix charge can therefore be included by monotonicity. -/
theorem scale_potential_step {c L q a u q' a' b : ℕ} (hc : 4 ≤ c) (hL : 1 ≤ L)
    (rows : q' ≤ c * (q + b)) (marks : L ^ 2 * u ≤ a + c * q')
    (corners : a' ≤ a + c * (q + u)) :
    q' + a' + L * u ≤ c ^ 4 * (q + a + b) := by
  let B := q + a + b
  have one : 1 ≤ c := by omega
  have qB : q ≤ B := by dsimp [B]; omega
  have aB : a ≤ B := by dsimp [B]; omega
  have rowsB : q' ≤ c * B := rows.trans (Nat.mul_le_mul_left c (by dsimp [B]; omega))
  have hits : a + c * q' ≤ (1 + c ^ 2) * B := by
    calc
      _ ≤ B + c * (c * B) := Nat.add_le_add aB (Nat.mul_le_mul_left _ rowsB)
      _ = _ := by ring
  have weightedCuts : L * u ≤ (1 + c ^ 2) * B := by
    exact (Nat.mul_le_mul_right u (by simpa using Nat.pow_le_pow_right hL (show 1 ≤ 2 by decide))).trans
      (marks.trans hits)
  have prefixes : u ≤ (1 + c ^ 2) * B := by
    have mul : 1 * u ≤ L * u := Nat.mul_le_mul_right u hL
    exact (by simpa using mul : u ≤ L * u).trans weightedCuts
  have coefficient : c ^ 3 + c ^ 2 + 3 * c + 2 ≤ c ^ 4 := by
    have cube : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right one (by decide)
    have small : 3 * c + 2 ≤ 2 * c ^ 2 := by
      have four : 4 * c ≤ c ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right c hc
      omega
    calc
      _ ≤ 4 * c ^ 3 := by omega
      _ ≤ _ := by
        rw [show c ^ 4 = c * c ^ 3 by ring]
        exact Nat.mul_le_mul_right _ hc
  calc
    _ ≤ c * B + (B + c * (B + (1 + c ^ 2) * B)) + (1 + c ^ 2) * B :=
      Nat.add_le_add
        (Nat.add_le_add rowsB (corners.trans (Nat.add_le_add aB
          (Nat.mul_le_mul_left c (Nat.add_le_add qB prefixes))))) weightedCuts
    _ = (c ^ 3 + c ^ 2 + 3 * c + 2) * B := by ring
    _ ≤ _ := Nat.mul_le_mul_right B coefficient

/-- Initialization uses the actual empty-system size and zero prior corners.
The manuscript takes `2 * c^4 ≤ L` before absorbing the loss. -/
theorem scale_potential_initial {c L m u q' a' b : ℕ} (hc : 4 ≤ c) (hL : 2 ≤ L)
    (hm : 1 + m ≤ c) (hb : 1 ≤ b)
    (rows : q' ≤ c * ((1 + m) + b)) (marks : L ^ 2 * u ≤ c * q')
    (corners : a' ≤ c * ((1 + m) + u)) :
    q' + a' + L * u ≤ c ^ 4 * b := by
  have q0 : 1 + m ≤ c * b := by
    exact hm.trans (by simpa using Nat.mul_le_mul_left c hb)
  have rowsB : q' ≤ c * (c + 1) * b := by
    calc
      _ ≤ c * (c * b + b) := rows.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right q0 b))
      _ = _ := by ring
  have weightedCuts : 2 * (L * u) ≤ c * q' := by
    calc
      _ ≤ L * (L * u) := Nat.mul_le_mul_right _ hL
      _ = L ^ 2 * u := by ring
      _ ≤ _ := marks
  have prefixes : 2 * u ≤ c * q' := by
    have one : 1 ≤ L := by omega
    have mul : u ≤ L * u := by simpa using Nat.mul_le_mul_right u one
    exact (Nat.mul_le_mul_left 2 mul).trans weightedCuts
  have doubledCorners : 2 * a' ≤ (2 * c) * (1 + m) + c ^ 2 * q' := by
    calc
      _ ≤ 2 * (c * ((1 + m) + u)) := Nat.mul_le_mul_left _ corners
      _ = 2 * c * (1 + m) + c * (2 * u) := by ring
      _ ≤ _ := by
        rw [pow_two, Nat.mul_assoc c c q']
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ prefixes) _
  have coefficient : (c + 2) * (c + 1) + 2 ≤ 2 * c ^ 2 := by
    have four : 4 * c ≤ c ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right c hc
    rw [show (c + 2) * (c + 1) + 2 = c ^ 2 + (3 * c + 4) by ring]
    omega
  have small : c ^ 2 + c + 2 ≤ c * (c + 2) := by
    rw [show c * (c + 2) = c ^ 2 + 2 * c by ring]
    omega
  have doubled : 2 * (q' + a' + L * u) ≤ 2 * (c ^ 4 * b) := by
    calc
      _ = 2 * q' + 2 * a' + 2 * (L * u) := by ring
      _ ≤ 2 * q' + ((2 * c) * (1 + m) + c ^ 2 * q') + c * q' :=
        Nat.add_le_add (Nat.add_le_add_left doubledCorners _) weightedCuts
      _ = (c ^ 2 + c + 2) * q' + (2 * c) * (1 + m) := by ring
      _ ≤ (c * (c + 2)) * (c * (c + 1) * b) + (2 * c) * (c * b) :=
        Nat.add_le_add (Nat.mul_le_mul small rowsB) (Nat.mul_le_mul_left _ q0)
      _ = c ^ 2 * b * ((c + 2) * (c + 1) + 2) := by ring
      _ ≤ c ^ 2 * b * (2 * c ^ 2) := Nat.mul_le_mul_left _ coefficient
      _ = _ := by ring
  omega

/-- Shift the positive scales onto the zero-based finite sum used by
`absorb_loss`. The threshold at the empty system is unused by the sum. -/
theorem scale_potential_absorb (h : ℕ) {c L m : ℕ} (d b Q A U : ℕ → ℕ)
    (hc : 4 ≤ c) (hL : 2 * c ^ 4 ≤ L) (hm : 1 + m ≤ c)
    (emptyRows : Q 0 = 1 + m) (emptyCorners : A 0 = 0) (firstSpine : 1 ≤ b 1)
    (shrink : ∀ i, i + 1 < h → d (i + 2) * L ≤ d (i + 1))
    (counts : ∀ i, i < h →
      Q (i + 1) ≤ c * (Q i + b (i + 1)) ∧
      L ^ 2 * U i ≤ A i + c * Q (i + 1) ∧
      A (i + 1) ≤ A i + c * (Q i + U i)) :
    (∑ i ∈ range h, d (i + 1) * scale_potential L Q A U i) ≤
      2 * c ^ 4 * (∑ i ∈ range h, d (i + 1) * b (i + 1)) := by
  cases h with
  | zero => simp
  | succ h =>
    have cpos : 1 ≤ c ^ 4 := by
      simpa only [one_pow] using Nat.pow_le_pow_left (show 1 ≤ c by omega) 4
    have Ltwo : 2 ≤ L := by omega
    refine absorb_loss (h + 1) (c ^ 4) L (fun i => d (i + 1))
      (scale_potential L Q A U) (fun i => b (i + 1)) hL ?_ shrink ?_
    · obtain ⟨rows, marks, corners⟩ := counts 0 (by omega)
      rw [emptyRows] at rows corners
      simp only [emptyCorners, Nat.zero_add] at marks corners
      exact scale_potential_initial hc Ltwo hm firstSpine rows marks corners
    · intro i hi
      obtain ⟨rows, marks, corners⟩ := counts (i + 1) hi
      calc
        scale_potential L Q A U (i + 1) ≤
            c ^ 4 * (Q (i + 1) + A (i + 1) + b (i + 2)) :=
          scale_potential_step hc (by omega) rows marks corners
        _ ≤ c ^ 4 * (scale_potential L Q A U i + b (i + 2)) :=
          Nat.mul_le_mul_left _ (by unfold scale_potential; omega)

/-- Combine the absorbed natural count with the charge of the selected
residue class, presenting the quotient as in the manuscript. -/
theorem scale_potential_quotient {h c a M : ℕ} (d P b : ℕ → ℕ) (ha : 0 < a)
    (absorb : (∑ i ∈ range h, d i * P i) ≤ 2 * c ^ 4 * (∑ i ∈ range h, d i * b i))
    (charge : a * (∑ i ∈ range h, d i * b i) ≤ 2 * M) :
    ((∑ i ∈ range h, d i * P i : ℕ) : ℝ) ≤ 4 * (c : ℝ) ^ 4 * M / a := by
  have bound : a * (∑ i ∈ range h, d i * P i) ≤ 4 * c ^ 4 * M := by
    calc
      _ ≤ a * (2 * c ^ 4 * (∑ i ∈ range h, d i * b i)) := Nat.mul_le_mul_left _ absorb
      _ = (2 * c ^ 4) * (a * (∑ i ∈ range h, d i * b i)) := by ac_rfl
      _ ≤ (2 * c ^ 4) * (2 * M) := Nat.mul_le_mul_left _ charge
      _ = _ := by ring
  apply (le_div_iff₀ (by exact_mod_cast ha : (0 : ℝ) < a)).mpr
  rw [mul_comm]
  exact_mod_cast bound

end Lax610153Proofs
