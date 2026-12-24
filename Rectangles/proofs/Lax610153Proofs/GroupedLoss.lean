import Lax610153Proofs.Loss
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The arithmetic of revised TeX lines 1570–1611. The counts and the
geometric charges are inputs. The grouped subdivision is a separate
obligation.
-/
namespace Lax610153Proofs

open Finset

/-- Weighted sum over positive scales, with scale zero excluded. -/
def positive_scale_total (h : ℕ) (d f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range h, d (i+1) * f (i+1)

/-- Weighted sum over scales preceding a selected positive scale. -/
def preceding_scale_total (h : ℕ) (d f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range h, d i * f i

private theorem preceding_le_positive (h : ℕ) (d f : ℕ → ℕ) (zero : f 0 = 0) :
    preceding_scale_total h d f ≤ positive_scale_total h d f := by
  cases h with
  | zero => simp [preceding_scale_total, positive_scale_total]
  | succ h =>
    unfold preceding_scale_total positive_scale_total
    rw [Finset.sum_range_succ' (fun i => d i * f i), zero, mul_zero, add_zero]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ h))

/-- The weighted inequalities in lines 1594–1595. The cost of each
selected prefix uses the preceding threshold and the corner recurrence
starts after the initial horizontal slabs. -/
theorem grouped_weighted_totals (h : ℕ) {c H L : ℕ} (d Q A U : ℕ → ℕ)
    (ratio : ∀ i < h, d i = L * d (i+1))
    (zeroA : A 0 = 0) (firstA : A 1 = 0)
    (marks : ∀ i < h, L^2 * U i ≤ A i + c * Q (i+1))
    (corners : ∀ i, i+1 < h → A (i+2) ≤ A (i+1) + H * (Q (i+1) + U (i+1))) :
    let BQ := positive_scale_total h d Q
    let BA := positive_scale_total h d A
    let BU := preceding_scale_total h d U
    L^2 * BU ≤ BA + c*L*BQ ∧ L*BA ≤ BA + H*(BQ+BU) := by
  dsimp only
  constructor
  · have step (i : ℕ) (hi : i < h) :
        L^2 * (d i * U i) ≤ d i * A i + (c*L) * (d (i+1) * Q (i+1)) := by
      calc
        _ = d i * (L^2 * U i) := by ring
        _ ≤ d i * (A i + c * Q (i+1)) := Nat.mul_le_mul_left _ (marks i hi)
        _ = _ := by
          rw [Nat.mul_add, ratio i hi]
          ring
    calc
      L^2 * preceding_scale_total h d U =
          ∑ i ∈ range h, L^2 * (d i * U i) := Finset.mul_sum ..
      _ ≤ ∑ i ∈ range h, (d i * A i + (c*L) * (d (i+1) * Q (i+1))) :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.mp hi)
      _ = preceding_scale_total h d A + c*L*positive_scale_total h d Q := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
      _ ≤ _ := Nat.add_le_add_right (preceding_le_positive h d A zeroA) _
  · cases h with
    | zero => simp [positive_scale_total, preceding_scale_total]
    | succ h =>
      have step (i : ℕ) (hi : i < h) :
          L * (d (i+2) * A (i+2)) ≤
            d (i+1) * A (i+1) + H*(d (i+1) * Q (i+1) + d (i+1) * U (i+1)) := by
        have available : i+1 < h+1 := by omega
        calc
          _ = d (i+1) * A (i+2) := by rw [ratio (i+1) available]; ring
          _ ≤ d (i+1) * (A (i+1) + H*(Q (i+1) + U (i+1))) :=
            Nat.mul_le_mul_left _ (corners i available)
          _ = _ := by ring
      have dropFirst : positive_scale_total (h+1) d A =
          ∑ i ∈ range h, d (i+2) * A (i+2) := by
        unfold positive_scale_total
        rw [Finset.sum_range_succ', firstA, mul_zero, add_zero]
      have shiftU : (∑ i ∈ range h, d (i+1) * U (i+1)) ≤ preceding_scale_total (h+1) d U := by
        unfold preceding_scale_total
        rw [Finset.sum_range_succ']
        exact Nat.le_add_right _ _
      have extend (f : ℕ → ℕ) : positive_scale_total h d f ≤ positive_scale_total (h+1) d f :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ h))
      calc
        L * positive_scale_total (h+1) d A =
            ∑ i ∈ range h, L * (d (i+2) * A (i+2)) := by rw [dropFirst, Finset.mul_sum]
        _ ≤ ∑ i ∈ range h,
            (d (i+1) * A (i+1) + H*(d (i+1) * Q (i+1) + d (i+1) * U (i+1))) :=
          Finset.sum_le_sum fun i hi => step i (Finset.mem_range.mp hi)
        _ = positive_scale_total h d A +
            H*(positive_scale_total h d Q + ∑ i ∈ range h, d (i+1) * U (i+1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
          rfl
        _ ≤ _ := Nat.add_le_add (extend A)
          (Nat.mul_le_mul_left H (Nat.add_le_add (extend Q) shiftU))

/-- Absorption retains the factor of L from the preceding cut scale. -/
theorem grouped_absorb {L H c BQ BA BU : ℕ}
    (two : 2 ≤ L) (large : 2*H ≤ L) (coefficient : 1 ≤ c)
    (marks : L^2 * BU ≤ BA + c*L*BQ) (corners : L*BA ≤ BA + H*(BQ+BU)) :
    BA ≤ BQ+BU ∧ L*BU ≤ 2*c*BQ := by
  have twoR : (2 : ℝ) ≤ L := by exact_mod_cast two
  have largeR : 2*(H : ℝ) ≤ L := by exact_mod_cast large
  have coefficientR : (1 : ℝ) ≤ c := by exact_mod_cast coefficient
  have marksR : (L : ℝ)^2 * BU ≤ BA + c*L*BQ := by exact_mod_cast marks
  have cornersR : (L : ℝ)*BA ≤ BA + H*(BQ+BU) := by exact_mod_cast corners
  have cornerBound : (BA : ℝ) ≤ BQ+BU := by
    apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < L-1 by linarith)).mp
    calc
      (BA : ℝ)*(L-1) ≤ H*(BQ+BU) := by linarith only [cornersR]
      _ ≤ (BQ+BU)*(L-1) := by
        rw [mul_comm (H : ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have prefixBound : ((L : ℝ)^2-1)*BU ≤ (1+c*L)*BQ := by linarith only [marksR, cornerBound]
  have square : (L : ℝ)+2 ≤ (L : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr twoR) (show (0 : ℝ) ≤ L+1 by positivity)]
  have extra : (L : ℝ) ≤ c*L := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr coefficientR) (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have rearrange : (L : ℝ)*(1+c*L) ≤ (2*c)*((L : ℝ)^2-1) := by
    nlinarith only [extra, mul_le_mul_of_nonneg_left square (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have cutBound : (L : ℝ)*BU ≤ 2*c*BQ := by
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < (L : ℝ)^2-1 by linarith)).mp
    calc
      _ = (L : ℝ)*(((L : ℝ)^2-1)*BU) := by ring
      _ ≤ (L : ℝ)*((1+c*L)*BQ) := mul_le_mul_of_nonneg_left prefixBound (by positivity)
      _ = ((L : ℝ)*(1+c*L))*BQ := by ring
      _ ≤ ((2*c)*((L : ℝ)^2-1))*BQ := mul_le_mul_of_nonneg_right rearrange (by positivity)
      _ = _ := by ring
  exact ⟨by exact_mod_cast cornerBound, by exact_mod_cast cutBound⟩

/-- The row recurrence and the sparse-scale spine charge give line 1589. -/
theorem grouped_row_budget (h : ℕ) {c C L M : ℕ} (d Q b : ℕ → ℕ)
    (coeff : c ≤ C) (large : 2*C ≤ L) (first : Q 1 ≤ C*b 1)
    (ratio : ∀ i, i+1 < h → d (i+1) = L*d (i+2))
    (rows : ∀ i, i+1 < h → Q (i+2) ≤ c*(Q (i+1)+b (i+2)))
    (spines : positive_scale_total h d b ≤ 2*M) :
    positive_scale_total h d Q ≤ 4*C*M := by
  have absorbed : positive_scale_total h d Q ≤ 2*C*positive_scale_total h d b := by
    apply absorb_loss h C L (fun i => d (i+1)) (fun i => Q (i+1)) (fun i => b (i+1))
      large first
    · intro i hi
      rw [ratio i hi, mul_comm]
    · intro i hi
      exact (rows i hi).trans (Nat.mul_le_mul_right _ coeff)
  calc
    _ ≤ 2*C*positive_scale_total h d b := absorbed
    _ ≤ 2*C*(2*M) := Nat.mul_le_mul_left _ spines
    _ = _ := by ring

/-- The manuscript's empty-system size suffices for the first row count. -/
theorem grouped_first_row {m c q b : ℕ} (hc : 2 ≤ c) (initial : 1+m ≤ c) (spine : 1 ≤ b)
    (rows : q ≤ c*((1+m)+b)) : q ≤ c^4*b := by
  have size : 1+m ≤ c*b := initial.trans (by simpa using Nat.mul_le_mul_left c spine)
  have square : c+1 ≤ c^2 := by
    have twice : 2*c ≤ c^2 := by simpa [pow_two] using Nat.mul_le_mul_right c hc
    omega
  calc
    q ≤ c*(c*b+b) := rows.trans (Nat.mul_le_mul_left c (Nat.add_le_add_right size b))
    _ = (c*(c+1))*b := by ring
    _ ≤ (c*c^2)*b := Nat.mul_le_mul_right b (Nat.mul_le_mul_left c square)
    _ = c^3*b := by ring
    _ ≤ c^4*b := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by omega) (by decide))

/-- The choice of the dyadic ratio in line 1602 simultaneously meets the
two absorption thresholds and lies within a factor of two of its target. -/
theorem grouped_dyadic_gap {C H : ℕ} (hc : 2 ≤ C) (hh : 1 ≤ H) :
    let target := C^4*H
    let L := 2^Nat.clog 2 target
    2*C ≤ L ∧ 2*H ≤ L ∧ target ≤ L ∧ L < 2*target := by
  intro target L
  have reaches : target ≤ L := Nat.le_pow_clog (by decide) _
  have twice : 2*C ≤ C^4 := by
    have lower : 2*C ≤ C^2 := by simpa [pow_two] using Nat.mul_le_mul_right C hc
    exact lower.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have targetC : C^4 ≤ target := by
    change C^4 ≤ C^4*H
    simpa using Nat.mul_le_mul_left (C^4) hh
  have twoPower : 2 ≤ C^4 := by omega
  refine ⟨twice.trans (targetC.trans reaches),
    (Nat.mul_le_mul_right H twoPower).trans reaches, reaches, ?_⟩
  have targetLarge : 1 < target := by omega
  have exponentPositive : 0 < Nat.clog 2 target := by
    by_contra! zero
    have eq : Nat.clog 2 target = 0 := by omega
    have cap := reaches
    change target ≤ 2^Nat.clog 2 target at cap
    rw [eq, pow_zero] at cap
    omega
  have previous : 2^(Nat.clog 2 target).pred < target :=
    Nat.pow_pred_clog_lt_self (by decide) targetLarge
  change 2^Nat.clog 2 target < 2*target
  conv_lhs => rw [← Nat.succ_pred_eq_of_pos exponentPositive, pow_succ, mul_comm]
  exact Nat.mul_lt_mul_of_pos_left previous (by decide)

/-- The explicit §4 parameters give a polynomial ratio in Z. -/
theorem grouped_polynomial_gap {Z : ℕ} (size : 2 ≤ Z) :
    let C := (Z^32)^4
    let r := C^8
    let H := (r*Z)^8
    let L := 2^Nat.clog 2 (C^4*H)
    L ≤ Z^8713 := by
  intro C r H L
  have C_eq : C = Z^128 := by unfold C; rw [← pow_mul]
  have r_eq : r = Z^1024 := by unfold r; rw [C_eq, ← pow_mul]
  have H_eq : H = Z^8200 := by unfold H; rw [r_eq, ← pow_succ, ← pow_mul]
  have target : C^4*H = Z^8712 := by rw [C_eq, H_eq, ← pow_mul, ← pow_add]
  have cLarge : 2 ≤ C := C_eq ▸
    size.trans (Nat.le_pow (by decide : 0 < 128))
  have positiveZ : 0 < Z := lt_of_lt_of_le (by decide : 0 < 2) size
  have positiveR : 0 < r := Nat.pow_pos (lt_of_lt_of_le (by decide : 0 < 2) cLarge)
  have hLarge : 1 ≤ H := Nat.one_le_pow _ _ (Nat.mul_pos positiveR positiveZ)
  have upper := (grouped_dyadic_gap cLarge hLarge).2.2.2
  change L < 2*(C^4*H) at upper
  rw [target] at upper
  calc
    L ≤ 2*Z^8712 := upper.le
    _ ≤ Z*Z^8712 := Nat.mul_le_mul_right _ size
    _ = _ := by rw [← pow_succ']

/-- A convenient sufficient numerical condition for the final comparison
with the allotted non-pairing loss at line 1606. -/
theorem grouped_accuracy {c : ℕ} {ρ : ℝ} (hc : 2 ≤ c) (reciprocal : 1 ≤ ρ*c) :
    32*(c : ℝ) ≤ ρ*((c^4 : ℕ) : ℝ)^3 := by
  have bound : (32 : ℝ) ≤ (c : ℝ)^10 := by
    exact_mod_cast ((by decide : 32 ≤ 2^10).trans (Nat.pow_le_pow_left hc 10))
  calc
    32*(c : ℝ) ≤ (c : ℝ)^10*c := mul_le_mul_of_nonneg_right bound (by positivity)
    _ = 1*((c : ℝ)^10*c) := by ring
    _ ≤ (ρ*c)*((c : ℝ)^10*c) := mul_le_mul_of_nonneg_right reciprocal (by positivity)
    _ = _ := by push_cast; ring

/-- Lines 1605–1606 from the weighted row and selected-prefix bounds. -/
theorem grouped_cut_loss {c C H L r M BQ BU : ℕ} {ρ : ℝ}
    (posC : 0 < C) (posH : 1 ≤ H) (gap : C^4*H ≤ L) (groupSize : r = C^8)
    (rows : BQ ≤ 4*C*M) (prefixBudget : L*BU ≤ 2*c*BQ)
    (accuracy : 32*(c : ℝ) ≤ ρ*(C : ℝ)^3) :
    ((c : ℝ)/L + c/Real.sqrt (r : ℝ))*BQ + H*(BU : ℝ) ≤ (ρ/2)*M := by
  have cpos : (0 : ℝ) < C := by exact_mod_cast posC
  have hpos : (1 : ℝ) ≤ H := by exact_mod_cast posH
  have gapR : (C : ℝ)^4*H ≤ L := by exact_mod_cast gap
  have powPos : (0 : ℝ) < (C : ℝ)^4 := pow_pos cpos _
  have cBound : (C : ℝ)^4 ≤ L :=
    (le_mul_of_one_le_right powPos.le hpos).trans gapR
  have Lpos : (0 : ℝ) < L := powPos.trans_le cBound
  have rowsR : (BQ : ℝ) ≤ 4*C*M := by exact_mod_cast rows
  have root : Real.sqrt (r : ℝ) = (C : ℝ)^4 := by
    have raised : (r : ℝ) = ((C : ℝ)^4)^2 := by
      rw [groupSize]
      push_cast
      ring
    rw [raised, Real.sqrt_sq powPos.le]
  have prefixR : (L : ℝ)*BU ≤ 2*c*BQ := by exact_mod_cast prefixBudget
  have cut : (BU : ℝ) ≤ 2*c*BQ/L := by
    apply (le_div_iff₀ Lpos).mpr
    simpa only [mul_comm (BU : ℝ)] using prefixR
  have reciprocal : (c : ℝ)/L ≤ c/(C : ℝ)^4 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg c) powPos cBound
  have scaleH : (H : ℝ)/L ≤ 1/(C : ℝ)^4 := by
    apply (div_le_div_iff₀ Lpos powPos).mpr
    simpa only [one_mul, mul_comm (H : ℝ)] using gapR
  have cutCoeff : (2*(c : ℝ))*(H/L) ≤ 2*c*(1/(C : ℝ)^4) :=
    mul_le_mul_of_nonneg_left scaleH (by positivity)
  have coefficients : (c : ℝ)/L + c/(C : ℝ)^4 + 2*c*((H : ℝ)/L) ≤ 4*c/(C : ℝ)^4 := by
    calc
      _ ≤ (c : ℝ)/(C : ℝ)^4 + c/(C : ℝ)^4 + 2*c*(1/(C : ℝ)^4) :=
        add_le_add (add_le_add reciprocal (le_refl _)) cutCoeff
      _ = 4*(c : ℝ)/(C : ℝ)^4 := by ring
  have halfBudget : (16*(c : ℝ))/(C : ℝ)^3 ≤ ρ/2 := by
    apply (div_le_iff₀ (pow_pos cpos 3)).mpr
    calc
      16*(c : ℝ) ≤ (ρ*(C : ℝ)^3)/2 := by linarith only [accuracy]
      _ = _ := by ring
  calc
    _ ≤ ((c : ℝ)/L + c/(C : ℝ)^4)*BQ + H*(2*c*BQ/L) := by
      rw [root]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left cut (Nat.cast_nonneg H))
    _ = ((c : ℝ)/L + c/(C : ℝ)^4 + 2*c*((H : ℝ)/L))*BQ := by ring
    _ ≤ (4*c/(C : ℝ)^4)*BQ := mul_le_mul_of_nonneg_right coefficients (by positivity)
    _ ≤ (4*c/(C : ℝ)^4)*(4*C*M) := mul_le_mul_of_nonneg_left rowsR (by positivity)
    _ = (16*c/(C : ℝ)^3)*M := by field_simp [ne_of_gt cpos]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right halfBudget (by positivity)

/-- Combine a uniform non-pairing bound with finite averaging over the
versions. The pairing and total-loss charges are explicit inputs. -/
theorem grouped_best_version {α : Type} [Fintype α] [Nonempty α] {m s M : ℕ} {ρ : ℝ}
    (hm : 0 < m) (hs : 0 < s) (pm : 16 ≤ ρ*m) (ps : 40 ≤ ρ*s)
    (paired other lost : α → ℕ)
    (average : (∑ v : α, (paired v : ℝ)) ≤
      (Fintype.card α : ℝ)*((2/(m : ℝ)+5/(s : ℝ))*M))
    (uniform : ∀ v, (other v : ℝ) ≤ (ρ/2)*M)
    (charge : ∀ v, lost v ≤ paired v + other v) :
    ∃ v, (lost v : ℝ) ≤ ρ*M := by
  have mpos : (0 : ℝ) < m := by exact_mod_cast hm
  have spos : (0 : ℝ) < s := by exact_mod_cast hs
  have rho : 0 ≤ ρ := by
    by_contra! negative
    linarith only [mul_neg_of_neg_of_pos negative mpos, pm]
  have boundM : (2 : ℝ)/m ≤ ρ/8 := by
    apply (div_le_iff₀ mpos).mpr
    linarith only [pm]
  have boundS : (5 : ℝ)/s ≤ ρ/8 := by
    apply (div_le_iff₀ spos).mpr
    linarith only [ps]
  let expected := ((2/(m : ℝ)+5/(s : ℝ))*M)
  have overAll : (∑ v : α, (paired v : ℝ)) ≤ ∑ _v : α, expected := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using average
  obtain ⟨v, _, best⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty overAll
  have allowance : expected ≤ (ρ/4)*M := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg M)
    linarith only [boundM, boundS]
  have combined : (lost v : ℝ) ≤ paired v + other v := by exact_mod_cast charge v
  exact ⟨v, by
    have spare : (0 : ℝ) ≤ ρ*M := mul_nonneg rho (Nat.cast_nonneg M)
    linarith only [combined, best.trans allowance, uniform v, spare]⟩


/-- Applying the weighted charge at each positive scale gives line 1605.
Each selected prefix is charged at its preceding threshold. -/
theorem grouped_charge_sums (h : ℕ) {c H L r : ℕ} (d Q U exceptional boundaries prefixes : ℕ → ℕ)
    (posL : 0 < L) (threshold : ∀ i < h, L ≤ d (i+1))
    (exceptionBound : ∀ i < h, exceptional (i+1) ≤ c*Q (i+1))
    (boundaryBound : ∀ i < h, (boundaries (i+1) : ℝ) ≤
      ((c : ℝ)/Real.sqrt (r : ℝ))*(d (i+1)*Q (i+1)))
    (prefixBound : ∀ i < h, prefixes i ≤ H*(d i*U i)) :
    (∑ i ∈ range h, (exceptional (i+1) + boundaries (i+1) + prefixes i : ℕ) : ℝ) ≤
      ((c : ℝ)/L + c/Real.sqrt (r : ℝ))*positive_scale_total h d Q +
        H*(preceding_scale_total h d U : ℝ) := by
  have Lpos : (0 : ℝ) < L := by exact_mod_cast posL
  have step (i : ℕ) (hi : i < h) :
      (exceptional (i+1) : ℝ) + boundaries (i+1) + prefixes i ≤
        ((c : ℝ)/L + c/Real.sqrt (r : ℝ))*(d (i+1)*Q (i+1)) + H*(d i*U i) := by
    have scaleR : (L : ℝ) ≤ d (i+1) := by exact_mod_cast threshold i hi
    have exceptionR : (exceptional (i+1) : ℝ) ≤ c*Q (i+1) := by
      exact_mod_cast exceptionBound i hi
    have prefixR : (prefixes i : ℝ) ≤ H*(d i*U i) := by exact_mod_cast prefixBound i hi
    have exceptionScaled : (exceptional (i+1) : ℝ) ≤ ((c : ℝ)/L)*(d (i+1)*Q (i+1)) := by
      calc
        _ ≤ (c : ℝ)*Q (i+1) := exceptionR
        _ = ((c : ℝ)/L)*(L*Q (i+1)) := by field_simp [ne_of_gt Lpos]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right scaleR (by positivity)) (by positivity)
    calc
      _ ≤ ((c : ℝ)/L)*(d (i+1)*Q (i+1)) +
          ((c : ℝ)/Real.sqrt (r : ℝ))*(d (i+1)*Q (i+1)) + H*(d i*U i) :=
        add_le_add (add_le_add exceptionScaled (boundaryBound i hi)) prefixR
      _ = _ := by ring
  push_cast [positive_scale_total, preceding_scale_total]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => step i (Finset.mem_range.mp hi)

/-- The bound obtained by substituting the polynomial ratio into
the stated width exponent at line 1616. -/
theorem grouped_polynomial_width {Z : ℕ} (size : 2 ≤ Z) :
    let C := (Z^32)^4
    let r := C^8
    let H := (r*Z)^8
    let L := 2^Nat.clog 2 (C^4*H)
    L^130 ≤ Z^1132690 := by
  intro C r H L
  calc
    L^130 ≤ (Z^8713)^130 := Nat.pow_le_pow_left (grouped_polynomial_gap size) _
    _ = _ := by rw [← pow_mul]

end Lax610153Proofs
