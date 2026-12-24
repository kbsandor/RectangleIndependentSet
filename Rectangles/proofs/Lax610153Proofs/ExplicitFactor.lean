import Lax610153.RowAccounting

namespace Lax610153Proofs
open Lax610153.Versions (base)
open Lax610153.RowAccounting

private def Growth (z c p n : ℕ) := n ≤ c * z ^ p

private theorem growth_const (z c : ℕ) : Growth z c 0 c := by
  simp [Growth]

private theorem growth_atom {z n : ℕ} (h : n ≤ z) : Growth z 1 1 n := by
  simpa [Growth] using h

private theorem growth_add {z a b c d p q : ℕ} (one : 1 ≤ z)
    (ha : Growth z c p a) (hb : Growth z d q b) : Growth z (c + d) (max p q) (a + b) := by
  unfold Growth at *
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right one (le_max_left _ _))))
    (hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right one (le_max_right _ _))))

private theorem growth_mul {z a b c d p q : ℕ}
    (ha : Growth z c p a) (hb : Growth z d q b) : Growth z (c * d) (p + q) (a * b) := by
  unfold Growth at *
  rw [pow_add]
  calc
    a * b ≤ (c * z ^ p) * (d * z ^ q) := Nat.mul_le_mul ha hb
    _ = _ := by ac_rfl

private theorem growth_pow {z a c p : ℕ} (ha : Growth z c p a) (q : ℕ) :
    Growth z (c ^ q) (p * q) (a ^ q) := by
  unfold Growth at *
  rw [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left ha q

/-- The explicit one-level factor fits the power used in the first
recurrence when the manuscript's lower bounds on the parameters hold. -/
theorem explicit_factor (m s : ℕ) (hm : 4 ≤ m) (hs : 4 ≤ s) :
    let k := (base s) ^ m
    fullFactor m s k ≤ (m * s * k) ^ 32 := by
  intro k
  let Z := m * s * k
  have baseLarge : 320 ≤ base s := (by decide : 320 ≤ 20 * 4^3).trans (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hs 3))
  have basePositive : 1 ≤ base s := by omega
  have baseK : base s ≤ k := by
    simpa only [pow_one] using Nat.pow_le_pow_right basePositive (show 1 ≤ m by omega)
  have kLarge : 320 ≤ k := baseLarge.trans baseK
  have ZLarge : 512 ≤ Z := by
    calc
      512 ≤ 4 * 4 * 320 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hm hs) kLarge
  have one : 1 ≤ Z := by omega
  have mZ : m ≤ Z := by
    calc
      m = m * 1 * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left m (by omega)) (by omega)
  have sZ : s ≤ Z := by
    calc
      s = 1 * s * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right s (by omega)) (by omega)
  have kZ : k ≤ Z := by
    calc
      k = 1 * 1 * k := by simp
      _ ≤ _ := Nat.mul_le_mul_right k (Nat.mul_le_mul (by omega) (by omega))
  let c := growth_const Z
  let add := @growth_add Z
  let mul := @growth_mul Z
  have M := growth_atom mZ
  have S := growth_atom sZ
  have K := growth_atom kZ
  have B := growth_atom (baseK.trans kZ)
  have K1 := add one K (c 1)
  have chart {a d p : ℕ} (h : Growth Z d p a) :
      Growth Z (24 * (d + 2) + 6) p (chartCoefficient a) := by
    simpa [chartCoefficient] using add one (mul (c 24) (add one h (c 2))) (c 6)
  have divisions := add one (mul (c 6) (add one K (add one (c 12) (c 3)))) (c 1)
  have source := chart (add one (c 1) (mul divisions (mul (c 2) K)))
  have rows := mul (growth_pow K1 2) (chart (add one (add one (c 1) source) (c 1)))
  have insertion := mul (c 2) (add one (chart (c 2)) (add one (mul (c 24) (mul M rows)) (c 6)))
  have overlay := add one (chart (add one (mul (c 2) rows) insertion)) (chart insertion)
  have bank := mul (c 2) (add one overlay (mul (c 2) (mul (add one K (c 2)) overlay)))
  have cycle := mul (mul (add one (mul (mul (c 2) S) K1) (c 1)) bank) (mul S K1)
  have formal := add one (mul (c 2) rows) (mul (c 2)
    (add one (chart insertion) (mul (mul (c 4) (add one (mul (mul (c 4) S) K1) (c 2))) bank)))
  have residual := add one (mul (c 48) (add one (add one formal (mul (c 2) cycle)) (c 2))) (c 24)
  have path := mul (growth_pow (add one (mul B K1) (c 1)) 2)
    (add one (mul (c 24) (add one (add one residual (mul (c 2) cycle)) (c 2))) (c 12))
  have update := add one (add one cycle (mul (c 2) path)) divisions
  have level := add one (c 57248) (mul update (c 85872))
  have row := add one (c 1) (mul M (add one
    (mul (growth_pow K1 2) (add one (mul (c 24) (add one
      (add one (c 1) (mul (c 2) K)) (c 2))) (c 12))) K))
  have full := mul row (mul level (c 2))
  have coefficient : 2840873517164798037308480 ≤ Z ^ 14 :=
    (show 2840873517164798037308480 ≤ 512 ^ 14 by decide).trans (Nat.pow_le_pow_left ZLarge 14)
  calc
    fullFactor m s k ≤ 2840873517164798037308480 * Z ^ 18 := full
    _ ≤ Z ^ 14 * Z ^ 18 := Nat.mul_le_mul_right _ coefficient
    _ = _ := (pow_add Z 14 18).symm

end Lax610153Proofs
