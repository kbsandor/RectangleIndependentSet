import Lax610153.FastLift
import Mathlib.Tactic

namespace Lax610153Proofs

open Lax610153.FastLift
open Lax610153.Versions (base)

theorem fast_m_le_s (k : ℕ) : m k ≤ s k :=
  Nat.le_self_pow (by decide : 2 ≠ 0) (m k)

theorem fast_scale_target (k : ℕ) : (C k)^4 * H k = (Z k)^8712 := by
  simp only [H, groupSize, C, c, mul_pow, ← pow_mul, ← pow_add]

theorem fast_gap_ge_target (k : ℕ) : (C k)^4 * H k ≤ gap k :=
  Nat.le_pow_clog (by decide) _

set_option exponentiation.threshold 9000 in
theorem fast_gap_ge_Z (k : ℕ) : Z k ≤ gap k :=
  (Nat.le_pow (Nat.succ_pos 8711)).trans (fast_scale_target k ▸ fast_gap_ge_target k)

theorem fast_gap_lower (k : ℕ) (pos : 0 < k) : k ≤ gap k ∧ 300000 ≤ gap k := by
  have hm : 1024 ≤ m k := by unfold m; omega
  have hs : 1024 ≤ s k := hm.trans (fast_m_le_s k)
  have hs' : k ≤ s k := (show k ≤ m k by unfold m; omega).trans (fast_m_le_s k)
  have hb : 0 < base (s k) := by unfold base; positivity
  have leZ : m k * s k ≤ Z k := Nat.le_mul_of_pos_right _ (pow_pos hb _)
  exact ⟨hs'.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans (leZ.trans (fast_gap_ge_Z k))),
    (by decide : 300000 ≤ 1024*1024).trans
      ((Nat.mul_le_mul hm hs).trans (leZ.trans (fast_gap_ge_Z k)))⟩

theorem fast_group_scale (k : ℕ) (pos : 0 < k) :
    2 * H k ≤ gap k ∧ 2 * (C k)^4 ≤ gap k := by
  have hz : 2 ≤ Z k := by
    have hm : 2 ≤ m k := by unfold m; omega
    have hs : 0 < s k := (by omega : 0 < m k).trans_le (fast_m_le_s k)
    have hb : 0 < base (s k) := by unfold base; positivity
    exact (hm.trans (Nat.le_mul_of_pos_right _ hs)).trans (Nat.le_mul_of_pos_right _ (pow_pos hb _))
  have hc : 2 ≤ C k := (hz.trans (Nat.le_pow (by decide : 0 < 32))).trans
    (Nat.le_pow (by decide : 0 < 4))
  have hh : 2 ≤ H k := (hz.trans (Nat.le_mul_of_pos_left _
    (pow_pos (by omega : 0 < C k) _))).trans (Nat.le_pow (by decide : 0 < 8))
  exact ⟨(Nat.mul_le_mul_right _ (hc.trans (Nat.le_pow (by decide : 0 < 4)))).trans
      (fast_gap_ge_target k),
    (by simpa only [Nat.mul_comm] using
      (Nat.mul_le_mul_left ((C k)^4) hh).trans (fast_gap_ge_target k))⟩

/-- With the actual quadratic run count, the width absorbs the cost of
protecting shells even when the segment budget is padded to L^17. -/
theorem fast_lift_width (k : ℕ) (pos : 0 < k) (t : ℕ) (ht : t ≤ 2048*(Nat.log 2 k + 1)) :
    let B := ((budget k)+3)^2+1
    300000 * (B + 100*B*t*k)^2 ≤ width k := by
  obtain ⟨hk,hbig⟩ := fast_gap_lower k pos
  let L := gap k
  let a := budget k
  let B := (a+3)^2+1
  let d := 1+100*(t*k)
  have ha : 3 ≤ a := (by omega : 3 ≤ L).trans (Nat.le_pow (by decide : 0 < 17))
  have large : 1 ≤ L := by omega
  have logLe : Nat.log 2 k + 1 ≤ 2*k := by have := Nat.log_le_self 2 k; omega
  have tLe : t ≤ L^2 := calc
    t ≤ 2048*(2*k) := ht.trans (Nat.mul_le_mul_left _ logLe)
    _ = 4096*k := by rw [← Nat.mul_assoc]
    _ ≤ L*L := Nat.mul_le_mul (by omega) hk
    _ = L^2 := (pow_two _).symm
  have tk : t*k ≤ L^3 := calc
    t*k ≤ L^2*L := Nat.mul_le_mul tLe hk
    _ = L^3 := (pow_succ _ _).symm
  have hB : B ≤ L^35 := calc
    B ≤ (2*a)^2+1 := Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 2) _
    _ ≤ 5*a^2 := by
      have one : 1 ≤ a^2 := pow_pos (by omega : 0 < a) _
      rw [mul_pow, show (2:ℕ)^2 = 4 by decide]
      omega
    _ ≤ L*L^34 := Nat.mul_le_mul (by omega) (by change (L^17)^2 ≤ L^34; rw [← pow_mul])
    _ = L^35 := (pow_succ' _ _).symm
  have hd : d ≤ L^4 := calc
    d ≤ 101*L^3 := by
      have le := Nat.mul_le_mul_left 100 tk
      have one : 1 ≤ L^3 := pow_pos (show 0 < L from large) _
      unfold d
      omega
    _ ≤ L*L^3 := Nat.mul_le_mul_right _ (by omega)
    _ = L^4 := (pow_succ' _ _).symm
  change 300000 * (B+100*B*t*k)^2 ≤ L^130
  calc
    _ = 300000 * (B*d)^2 := by unfold d; ring
    _ ≤ L*(L^35 * L^4)^2 := Nat.mul_le_mul hbig (Nat.pow_le_pow_left (Nat.mul_le_mul hB hd) 2)
    _ = L^79 := by rw [← pow_add, ← pow_mul, ← pow_succ']
    _ ≤ L^130 := Nat.pow_le_pow_right large (by decide)


set_option exponentiation.threshold 9000 in
/-- The scale gap absorbs the explicit absolute factor in the
existing rim and slab boundary bounds. -/
theorem fast_gap_absorbs_constant (k : ℕ) (pos : 0 < k) : 10^100 ≤ gap k := by
  have hm : 10 ≤ m k := by unfold m; omega
  have hs : 0 < s k := (by omega : 0 < m k).trans_le (fast_m_le_s k)
  have hb : 0 < base (s k) := by unfold base; positivity
  have le : 10 ≤ Z k := (hm.trans (Nat.le_mul_of_pos_right _ hs)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos hb _))
  calc
    10^100 ≤ (Z k)^100 := Nat.pow_le_pow_left le _
    _ ≤ (Z k)^8712 := Nat.pow_le_pow_right (by omega) (by decide)
    _ = (C k)^4 * H k := (fast_scale_target k).symm
    _ ≤ gap k := fast_gap_ge_target k

theorem fast_budget_absorbs_rim (k : ℕ) (pos : 0 < k) :
    10^100 * ((gap k)^2)^8 ≤ budget k := by
  calc
    _ ≤ gap k * ((gap k)^2)^8 := Nat.mul_le_mul_right _ (fast_gap_absorbs_constant k pos)
    _ = budget k := by unfold budget; rw [← pow_mul, ← pow_succ']

theorem fast_pairing_error (k : ℕ) (pos : 0 < k) :
    4 / (m k : ℚ) = (1 / (64*(k:ℚ))) / 4 := by
  unfold m
  push_cast
  have h : (0 : ℚ) < k := by exact_mod_cast pos
  field_simp; ring

theorem fast_secondary_error (k : ℕ) (pos : 0 < k) :
    16 * (c k : ℚ) / (C k : ℚ)^3 ≤ (1 / (64*(k:ℚ))) / 2 := by
  have hm : 1024*k ≤ m k := by unfold m; omega
  have hs : 2 ≤ s k := (by omega : 2 ≤ m k).trans (fast_m_le_s k)
  have hb : 0 < base (s k) := by unfold base; positivity
  have hZ : 2048*k ≤ Z k := by
    have hmul := Nat.mul_le_mul hm hs
    rw [show 1024*k*2 = 2048*k by omega] at hmul
    exact hmul.trans (Nat.le_mul_of_pos_right _ (pow_pos hb _))
  have hc : 2048*k ≤ c k := hZ.trans (Nat.le_pow (by decide : 0 < 32))
  have hcpos : 0 < c k := by omega
  have hCp : 0 < C k := by unfold C; positivity
  have hpow : 2048*k*c k ≤ (C k)^3 := calc
    _ ≤ c k * c k := Nat.mul_le_mul_right _ hc
    _ = (c k)^2 := (pow_two _).symm
    _ ≤ (c k)^12 := Nat.pow_le_pow_right hcpos (by decide)
    _ = (C k)^3 := by unfold C; rw [← pow_mul]
  have hcast : (2048:ℚ)*k*(c k:ℚ) ≤ (C k:ℚ)^3 := by exact_mod_cast hpow
  have hCq : (0 : ℚ) < (C k : ℚ)^3 := by exact_mod_cast (pow_pos hCp 3)
  have hkq : (0 : ℚ) < (128:ℚ)*k := by positivity
  rw [div_div, show 64*(k:ℚ)*2 = 128*(k:ℚ) by ring, div_le_div_iff₀ hCq hkq]
  simp only [one_mul]
  calc
    16 * (c k : ℚ) * (128 * (k : ℚ)) = 2048 * (k : ℚ) * (c k : ℚ) := by ring
    _ ≤ _ := hcast

end Lax610153Proofs
