import Lax610153Proofs.SegmentGrowth

namespace Lax610153Proofs

/-- The explicit width bound absorbs the machine exponent's constant
coefficient and its additive terms. -/
theorem machine_growth (d k : ℕ) (hk : 0 < k) :
    d * (Lax610153.Dissection.width k + k + 4) ≤
      2 ^ (2 ^ ((100000010 + d)*k*(Nat.log 2 k + 1))) := by
  let q := k*(Nat.log 2 k+1)
  let P := 2^(100000000*q)
  have hq : 1 ≤ q := Nat.mul_pos hk (Nat.succ_pos _)
  have kq : k ≤ q := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (Nat.le_add_left 1 (Nat.log 2 k))
  have qP : q ≤ P :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
      (by omega))
  have Ppos : 1 ≤ P := Nat.pow_pos (by decide)
  have kPow : k ≤ (2 : ℕ)^P :=
    (kq.trans qP).trans Nat.lt_two_pow_self.le
  have width : Lax610153.Dissection.width k ≤ 2^P := by
    simpa only [P, q, Nat.mul_assoc] using dissection_width_growth k hk
  have pos : 1 ≤ (2 : ℕ)^P := Nat.pow_pos (by decide)
  have expanded : Lax610153.Dissection.width k + k + 4 ≤ 2^(P+3) := by
    calc
      _ ≤ 8*((2 : ℕ)^P) := by omega
      _ = _ := by rw [pow_add, mul_comm]; rfl
  have difference : d+3 ≤ P*(d+3) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (d+3) Ppos
  have scale : 10+d ≤ (10+d)*q := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (10+d) hq
  have absorb : P+d+3 ≤ 2^((100000010+d)*q) := by
    calc
      _ ≤ P+P*(d+3) := by omega
      _ = P*(d+4) := by ring
      _ ≤ P*2^(d+3) := Nat.mul_le_mul_left P (Nat.lt_two_pow_self (n := d+3))
      _ = 2^(100000000*q+(d+3)) := (pow_add 2 _ _).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        rw [show (100000010+d)*q = 100000000*q+(10+d)*q by ring]
        omega
  rw [Nat.mul_assoc (100000010+d)]
  change _ ≤ 2^(2^((100000010+d)*q))
  calc
    _ ≤ 2^d * 2^(P+3) := Nat.mul_le_mul Nat.lt_two_pow_self.le expanded
    _ = 2^(P+d+3) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) absorb

/-- The logarithm after rounding up differs from that after rounding down
by at most one. -/
theorem log_ceil_floor (x : ℝ) :
    Nat.log 2 ⌊x⌋₊ ≤ Nat.log 2 ⌈x⌉₊ ∧
      Nat.log 2 ⌈x⌉₊ ≤ Nat.log 2 ⌊x⌋₊ + 1 := by
  refine ⟨Nat.log_mono_right (Nat.floor_le_ceil x),?_⟩
  have powBound : ⌈x⌉₊ ≤ 2^(Nat.log 2 ⌊x⌋₊+1) :=
    (Nat.ceil_le_floor_add_one (a := x)).trans (Nat.lt_pow_succ_log_self (by decide) _)
  simpa only [Nat.log_pow (by decide : 1 < 2)] using (Nat.log_mono_right (b := 2) powBound)

/-- Rounding the reciprocal of an accuracy below one costs at most a
factor of two and increases its discrete logarithm by at most one. -/
theorem machine_rounding {ε : ℝ} (positive : 0 < ε) (small : ε < 1) :
    let k := ⌈1/ε⌉₊
    0 < k ∧ (k : ℝ) ≤ 2*(1/ε) ∧
      Nat.log 2 ⌊1/ε⌋₊ ≤ Nat.log 2 k ∧ Nat.log 2 k ≤ Nat.log 2 ⌊1/ε⌋₊ + 1 := by
  intro k
  have one : (1 : ℝ) < 1/ε :=
    (lt_div_iff₀ positive).mpr (by simpa only [one_mul] using small)
  have nonneg : (0 : ℝ) ≤ 1/ε := one.le.trans' zero_le_one
  have kpos : (0 : ℝ) < k := (zero_lt_one.trans one).trans_le (Nat.le_ceil _)
  refine ⟨by exact_mod_cast kpos,?_,log_ceil_floor _⟩
  calc
    (k : ℝ) ≤ 1/ε+1 := (Nat.ceil_lt_add_one nonneg).le
    _ ≤ 1/ε+1/ε := add_le_add (le_refl _) one.le
    _ = 2*(1/ε) := (two_mul _).symm

end Lax610153Proofs
