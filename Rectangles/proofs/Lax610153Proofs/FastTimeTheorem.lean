import Lax610153Proofs.Rounding
import Lax610153Proofs.FastTimeGrowth
import Lax610153Proofs.FastLiftParameters
import Lax610153Proofs.Enumeration

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.BitStacks Lax610153.Ranking Lax610153.Definitions
open Lax610153.BinaryTime Lax610153.WeightedAlgorithm Lax610153.Dissection
open Lax263307.WeightedIndependentSet Lax610153.Regions Lax610153.Tabulation

/-- The §4 rectangle boundary complexity has a single-exponential bound. -/
theorem faster_rectangle_width_growth (k : ℕ) (hk : 0 < k) :
    Lax610153.FastLift.width k ≤ 2^(90000000000*k*(Nat.log 2 k+1)) := by
  unfold Lax610153.FastLift.width Lax610153.FastLift.gap
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (fast_gap_exponent k hk)) 130).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [show 635976000*k*(Nat.log 2 k+1)*130 = 82676880000*k*(Nat.log 2 k+1) by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- Any genuine dissection bound at a supplied width gives the executable
weighted rectangle approximation through its exact rank table. -/
theorem capped_rectangle_guarantee_of_valid {n : ℕ} (W : ℕ) (a : Bool) (B : Fin n → Box ℚ)
    (w : Fin n → ℚ) (ok : ∀ i, validBox a (B i)) (nn : ∀ i, 0 ≤ w i)
    (ε : ℚ) (he : 0 < ε) (geometry : ∀ v : Fin n → ℚ, (∀ i, 0 ≤ v i) →
      Structural (rankBox a B) W (frame n) v ε) :
    let S := Lax610153.FastTime.select W a B w
    Independent a B S ∧ ∀ U : Family n, Independent a B U → (1-ε)*weight w U ≤ weight w S := by
  obtain ⟨pos,_,val,_⟩ := clears_denominators w
  have hp : (0:ℚ) < commonDen w := by exact_mod_cast pos
  have nonneg (i : Fin n) : 0 ≤ cleared w i := by rw [val]; exact mul_nonneg hp.le (nn i)
  have same (S : Family n) : weight (cleared w) S = commonDen w * weight w S := by
    change (∑ i ∈ S, cleared w i) = (commonDen w:ℚ) * ∑ i ∈ S, w i
    simp only [Finset.mul_sum,val]
  rw [capped_table_select_eq, run_eq_answer]
  have properR := rank_proper_of_valid a B ok
  obtain ⟨ind,bound⟩ := ranked_approximation (rankBox a B) W (frame n) _ (cleared w)
    properR nonneg ε he.le (ranked_frame a B)
    (enumerate_exact_of_ranked_proper a B properR) (fun _ => geometry (cleared w) nonneg)
  refine ⟨(independent_iff_of_valid a B ok _).mpr ind,fun U hU => ?_⟩
  have scaled := bound U ((independent_iff_of_valid a B ok U).mp hU)
  rw [same,same,mul_left_comm] at scaled
  exact le_of_mul_le_mul_left scaled hp

theorem capped_rectangle_guarantee {n : ℕ} (W : ℕ) (a : Bool) (B : Fin n → Box ℚ)
    (w : Fin n → ℚ) (ok : ∀ i, proper (B i)) (nn : ∀ i, 0 ≤ w i)
    (ε : ℚ) (he : 0 < ε) (geometry : DissectionBound ε W) :
    let S := Lax610153.FastTime.select W a B w
    Independent a B S ∧ ∀ U : Family n, Independent a B U → (1-ε)*weight w U ≤ weight w S :=
  capped_rectangle_guarantee_of_valid W a B w
    (fun i => validBox_of_proper a (ok i)) nn ε he
    (fun v nonneg => geometry a B ok v nonneg _ (ranked_frame a B))

/-- The §4 machine theorem conditional on the geometrically faster
dissection. The cap header costs at most n+1 units, and the bit bound
uses the original rectangle instance length. -/
theorem faster_rectangle_time_of_dissection
    (geometry : ∀ k : ℕ, 0 < k → DissectionBound (1 / (k : ℚ)) (Lax610153.FastLift.width k)) :
    ∃ (p : Code) (C d : ℕ), 0 < C ∧ 0 < d ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      let k := ⌈1 / ε⌉₊
      let W := Lax610153.FastLift.width k
      ∀ {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      (∀ i, proper (B i)) → (∀ i, 0 ≤ w i) →
      let S := Lax610153.FastTime.select W a B w
      let N := Lax610153.MainTime.instanceLength B w
      let fuel := Lax610153.BinaryTime.allowance d n W (Lax610153.FastTime.inputLength W B w)
      ∃ y t, Rep S y ∧
        execute fuel p (initial (bits (Lax610153.FastTime.input W a B w))) =
          some (initial (bits y),t) ∧
        t ≤ (max n 2) ^ (2^(C*k*(Nat.log 2 k+1))) * (N+2)^d ∧
        Independent a B S ∧
        ∀ U : Family n, Independent a B U →
          (1-ε) * (weight w U : ℝ) ≤ weight w S := by
  obtain ⟨p,d,hd,run⟩ := capped_rectangle_table_machine
  refine ⟨p,90000000000+d+1,d,by omega,hd,?_⟩
  intro ε pos small k W n a B w ok nn S N fuel
  have hk : 0 < k := (machine_rounding pos small).1
  have large : 2 ≤ W := by
    have h := (fast_gap_lower k hk).2
    exact (by omega : 2 ≤ Lax610153.FastLift.gap k).trans (Nat.le_pow (by decide : 0 < 130))
  obtain ⟨y,t,rep,exec,time⟩ := run W a B w large ok nn
  have bound := (capped_allowance_bound d W B w hd).trans
    (Nat.mul_le_mul_right ((N+2)^d)
      (Nat.pow_le_pow_right (by omega : 0 < max n 2)
        (fast_exponent_absorbs (d:=d) hk (faster_rectangle_width_growth k hk))))
  have loss : (0 : ℚ) < 1 / (k : ℚ) := by positivity
  obtain ⟨ind,ratio⟩ := capped_rectangle_guarantee W a B w ok nn _ loss (geometry k hk)
  refine ⟨y,t,rep,exec,time.trans bound,ind,fun U hU => ?_⟩
  have err : (1 : ℝ) / (k : ℝ) ≤ ε := by
    have e := (rounded_accuracy 1 Nat.one_pos ε pos).2
    rwa [max_eq_right hk] at e
  have retained : (1 - 1 / (k : ℝ)) * (weight w U : ℝ) ≤ weight w S := by
    simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_natCast]
      using (Rat.cast_le (K:=ℝ)).mpr (ratio U hU)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left err 1)
    (by exact_mod_cast Finset.sum_nonneg (fun i (_ : i ∈ U) => nn i))).trans retained

end Lax610153Proofs
