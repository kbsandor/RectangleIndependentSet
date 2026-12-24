import Lax610153Proofs.FastLiftParameters
import Lax610153Proofs.PolyWidth

namespace Lax610153Proofs
open Lax610153.CodeLength Lax610153.Computing Lax610153.CappedWidth
open Lax610153.FastLift

private theorem poly_rounded_power {I : Type} {c : Ctx I} {cap target : I → ℕ}
    (pc : Poly c cap) (pt : Poly c target) (le : ∀ i, target i ≤ cap i) :
    Poly c (fun i => min (cap i) (2^Nat.clog 2 (target i))) := by
  let state (i : I) (j : ℕ) := min (cap i) (2^min j (Nat.clog 2 (target i)))
  obtain ⟨e, size⟩ := poly_len pc
  have h : Poly c (fun i => state i (cap i)) := by
    refine poly_iter state pc ?_ ⟨e,?_⟩ ?_
    · simpa only [state,Nat.zero_min,pow_zero] using poly_min pc (poly_const c 1)
    · intro i j _
      simp only [len_nat] at size ⊢
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_left _ _)) _).trans (size i)
    · intro J d r u ext _ _ old
      have next := poly_min (poly_pull pc ext) (poly_mul old (poly_const d 2))
      refine poly_congr (poly_if (poly_le (poly_pull pt ext) old) old next) (fun j => ?_)
      let i := r j
      let k := u j
      change (if target i ≤ state i k then state i k else min (cap i) (state i k * 2)) =
        state i (k+1)
      by_cases h : Nat.clog 2 (target i) ≤ k
      · have hit : target i ≤ state i k := by
          dsimp [state]
          rw [min_eq_right h]
          exact le_min (le i) (Nat.le_pow_clog (by decide) _)
        rw [if_pos hit]
        simp only [state,min_eq_right h,min_eq_right (h.trans (Nat.le_succ _))]
      · have h' : k+1 ≤ Nat.clog 2 (target i) := by omega
        have ht : ¬ target i ≤ state i k := by
          intro atState
          have pre : target i ≤ 2^k := by
            exact atState.trans ((min_le_right _ _).trans_eq
              (congrArg (fun t : ℕ => 2^t) (min_eq_left (by omega))))
          exact h ((Nat.clog_le_iff_le_pow (by decide)).mpr pre)
        rw [if_neg ht]
        simp only [state,min_eq_left (show k ≤ Nat.clog 2 (target i) by omega),
          min_eq_left h',clamp_mul_left,pow_succ]
  refine poly_congr h (fun i => ?_)
  unfold state
  rw [min_eq_right ((Nat.clog_le_iff_le_pow (by decide)).mpr
    ((le i).trans Nat.lt_two_pow_self.le))]

theorem cap_round_target (cap t : ℕ) :
    min cap (2^Nat.clog 2 (min cap t)) = min cap (2^Nat.clog 2 t) := by
  by_cases le : t ≤ cap
  · rw [min_eq_right le]
  · have ge : cap ≤ t := by omega
    rw [min_eq_left ge,min_eq_left (Nat.le_pow_clog (by decide) cap),
      min_eq_left (ge.trans (Nat.le_pow_clog (by decide) t))]

theorem cap_power_base (cap b e : ℕ) :
    min cap ((min cap b)^e) = min cap (b^e) := by
  by_cases h : b ≤ cap
  · rw [min_eq_right h]
  · cases e with
    | zero => simp only [pow_zero]
    | succ e =>
      have le : cap ≤ b := by omega
      rw [min_eq_left le,min_eq_left (Nat.le_pow (Nat.succ_pos e)),
        min_eq_left (le.trans (Nat.le_pow (Nat.succ_pos e)))]

theorem cap_mul_operands (cap a b : ℕ) :
    cappedMul cap a b = min cap (a*b) := by
  unfold cappedMul
  rw [clamp_mul_left, mul_comm a, clamp_mul_left, mul_comm b]

private theorem poly_fast_bound_unary {I : Type} {d : Ctx I} {cap k : I → ℕ}
    (exponent : ℕ) (pc : Poly d cap) (pk : Poly d k) :
    Poly d (fun i => min (cap i) (gap (k i)^exponent)) := by
  have pm : Poly d (fun i => m (k i)) :=
    poly_mul (poly_const d 16) (poly_mul (poly_const d 64) pk)
  have ps : Poly d (fun i => s (k i)) := by
    simpa only [s, pow_two] using poly_mul pm pm
  have psq : Poly d (fun i => (s (k i))^2) := by
    simpa only [pow_two] using poly_mul ps ps
  have pcube : Poly d (fun i => (s (k i))^3) := by
    simpa only [pow_succ _ 2] using poly_mul psq ps
  have pbase : Poly d (fun i => Lax610153.Versions.base (s (k i))) :=
    poly_mul (poly_const d 20) pcube
  have pK : Poly d (fun i => min (cap i) ((Lax610153.Versions.base (s (k i)))^(m (k i)))) :=
    poly_congr (poly_cappedPow pc pbase pm) (fun i => capped_pow_eq _ _ _)
  have pZ : Poly d (fun i => min (cap i) (Z (k i))) := by
    refine poly_congr (poly_cappedMul pc pK (poly_mul pm ps)) (fun i => ?_)
    simp only [cap_mul_operands,clamp_mul_left,Z,
      Nat.mul_comm ((Lax610153.Versions.base (s (k i)))^(m (k i)))]
  have ptarget : Poly d (fun i => min (cap i) ((Z (k i))^8712)) := by
    refine poly_congr (poly_cappedPow pc pZ (poly_const d 8712)) (fun i => ?_)
    rw [capped_pow_eq,cap_power_base]
  have pGap : Poly d (fun i => min (cap i) (gap (k i))) := by
    refine poly_congr (poly_rounded_power pc ptarget (fun _ => min_le_left _ _)) (fun i => ?_)
    rw [cap_round_target,gap,fast_scale_target]
  refine poly_congr (poly_cappedPow pc pGap (poly_const d exponent)) (fun i => ?_)
  rw [capped_pow_eq,cap_power_base]

private theorem poly_fast_capped_bound {I : Type} {d : Ctx I} {n k : I → ℕ}
    {e : ℕ} (he : 0 < e) (pn : Poly d n) (pk : Poly d (fun i => min (n i+1) (k i))) :
    Poly d (fun i => min (n i+1) (gap (k i)^e)) := by
  refine poly_congr (poly_fast_bound_unary e (poly_next pn) pk) (fun i => ?_)
  by_cases le : k i ≤ n i+1
  · rw [min_eq_right le]
  · have h : n i+1 ≤ k i := by omega
    have grows (q : ℕ) (hq : 0 < q) : q ≤ gap q^e :=
      (fast_gap_lower q hq).1.trans (Nat.le_pow he)
    rw [min_eq_left h,min_eq_left (grows _ (by omega)),
      min_eq_left (h.trans (grows _ (by omega)))]

/-- The faster rectangle width can be prepared from an ordinary accuracy
header by capping all large intermediate values at n+1. The ceiling of
the binary logarithm is implemented by a bounded doubling loop. -/
theorem poly_fast_capped_width {I : Type} {d : Ctx I} {n k : I → ℕ}
    (pn : Poly d n) (pk : Poly d (fun i => min (n i+1) (k i))) :
    Poly d (fun i => min (n i+1) (width (k i))) :=
  poly_fast_capped_bound (e:=130) (by decide) pn pk

/-- The same capped computation supplies the faster segment budget. -/
theorem poly_fast_capped_budget {I : Type} {d : Ctx I} {n k : I → ℕ}
    (pn : Poly d n) (pk : Poly d (fun i => min (n i+1) (k i))) :
    Poly d (fun i => min (n i+1) (budget (k i))) :=
  poly_fast_capped_bound (e:=17) (by decide) pn pk

end Lax610153Proofs
