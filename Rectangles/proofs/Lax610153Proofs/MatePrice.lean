import Lax610153.MixedCost
import Lax610153Proofs.RandomMate
import Mathlib.Tactic.GCongr

namespace Lax610153Proofs.MateRound
open Lax610153.Groups Lax610153.Predecessor Lax610153.Versions
open Lax610153.RandomMate Lax610153.MixedCost Lax610153.StripBounds Lax610153.CycleCosts

private theorem six_mul_clog_le {m : ℕ} (hm : 1024 ≤ m) : 6 * Nat.clog 2 m ≤ m := by
  have powBound (p : ℕ) (hp : 10 ≤ p) : 6 * (p+1) ≤ 2^p := by
    induction p with
    | zero => omega
    | succ p ih =>
      by_cases lo : 10 ≤ p
      · have prev := ih lo
        rw [pow_succ]
        omega
      · have eq : p = 9 := by omega
        subst p
        decide
  have close : m ≤ 2^(m/6) :=
    (show m ≤ 6*(m/6+1) by omega).trans (powBound _ (by omega))
  have clog : Nat.clog 2 m ≤ m/6 := Nat.clog_le_of_le_pow close
  omega

/-- The new mate rounds fit the existing repack allowance, even if
the base is increased from its previous value. -/
theorem step_budget {B : Cell} {T : Source B} {m s : ℕ}
    (hm : 1024 ≤ m) (hs : s = m^2) (hbase : 20*s^2 ≤ base s)
    (u : Record T m s) (t b : ℕ) :
    let k := (base s)^m
    let h := rounds m
    2*h ≤ m ∧
      2 * ((k+1)*2^h) * ((1000000000000*(s+1))^h * (t+b+u.D.ncard+T.U.ncard)) ≤
        repack u t b := by
  intro k h
  have roundsBound : 2*h ≤ m := by simpa only [h,rounds,← Nat.mul_assoc] using six_mul_clog_le hm
  refine ⟨roundsBound,?_⟩
  have sLarge : 1048576 ≤ s := by
    rw [hs]
    exact (show 1048576 = 1024^2 by decide).le.trans (Nat.pow_le_pow_left hm 2)
  have sPos : 0 < s := by omega
  have sq : 1000000000000 ≤ s^2 :=
    (show 1000000000000 ≤ 1048576^2 by decide).trans (Nat.pow_le_pow_left sLarge 2)
  have size : 2 ≤ base s :=
    (show 2 ≤ 20*s^2 by have := Nat.pow_pos sPos (n := 2); omega).trans hbase
  have growth : 1000000000000*(s+1) ≤ (base s)^2 := by
    have linear : s+1 ≤ 400*s^2 := by
      have le : s ≤ s^2 := by
        simpa only [pow_one] using (Nat.pow_le_pow_right sPos (by decide : 1 ≤ 2))
      omega
    calc
      _ ≤ s^2 * (400*s^2) := Nat.mul_le_mul sq linear
      _ = (20*s^2)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hbase 2
  have growthBound : (1000000000000*(s+1))^h ≤ k := by
    calc
      _ ≤ ((base s)^2)^h := Nat.pow_le_pow_left growth _
      _ = (base s)^(2*h) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) roundsBound
  have binaryBound : 2^h ≤ k :=
    (Nat.pow_le_pow_left size h).trans (Nat.pow_le_pow_right (by omega) (by omega))
  let y := chartSize u (2*t+b) + chartSize u b
  let input := t+b+u.D.ncard+T.U.ncard
  have cover : input ≤ y := by dsimp [input,y,chartSize]; omega
  have one : 1 ≤ s^2 := Nat.pow_pos sPos
  have scale : 2*(k+1)*k*k ≤ 4*s^2*(k+1)^3 := by
    calc
      _ ≤ 2*(k+1)*(k+1)*(k+1) := by gcongr <;> omega
      _ = 2*(k+1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have mid : (k+1)*y ≤ y+2*((k+2)*y) := by
    have le := Nat.mul_le_mul_right y (show k+1 ≤ k+2 by omega)
    omega
  calc
    _ ≤ 2*((k+1)*k)*(k*y) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ binaryBound))
        (Nat.mul_le_mul growthBound cover)
    _ = (2*(k+1)*k*k)*y := by ring
    _ ≤ (4*s^2*(k+1)^3)*y := Nat.mul_le_mul_right _ scale
    _ = (2*s*(k+1)) * (2*((k+1)*y)) * (s*(k+1)) := by ring
    _ ≤ cycleCost s k y ((k+2)*y) := by
      unfold cycleCost
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _)
        (Nat.mul_le_mul_left _ mid))
    _ ≤ repack u t b := by
      change cycleCost s k y ((k+2)*y) ≤ cycleCost s k y ((k+2)*y) + _
      exact Nat.le_add_right _ _

/-- Counting an arbitrary partial circuit twice for its two old
pieces still fits the cubic availability allowance. -/
theorem cyclic_step_budget {m s : ℕ} (hm : 1024 ≤ m) (hs : s = m^2) :
    s*(2*2^(rounds m)+1) < 20*s^3 := by
  have hm2 : 2 ≤ m := by omega
  have mp : 0 < m := by omega
  have cap := contraction_step_bound hm2
  have p2 : m^2 ≤ m^6 := Nat.pow_le_pow_right mp (by decide)
  have p5 : m^5 ≤ m^6 := Nat.pow_le_pow_right mp (by decide)
  have p6 : 0 < m^6 := Nat.pow_pos mp
  rw [hs]
  calc
    _ = 2*(m^2*2^(rounds m))+m^2 := by ring
    _ ≤ 16*m^5+m^2 := by omega
    _ < 20*m^6 := by omega
    _ = 20*(m^2)^3 := by ring

end Lax610153Proofs.MateRound
