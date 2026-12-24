import Lax610153Proofs.FastTimeTheorem
import Lax610153Proofs.FastTimeCap

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
open Lax610153.BitStacks Lax610153.Ranking Lax610153.Definitions
open Lax610153.BinaryTime Lax610153.Dissection Lax610153.WeightedAlgorithm
open Lax263307.WeightedIndependentSet Lax610153.Regions

private theorem faster_width_large {k : ℕ} (pos : 0 < k) :
    2 ≤ Lax610153.FastLift.width k := by
  have large := (fast_gap_lower k pos).2
  exact (by omega : 2 ≤ Lax610153.FastLift.gap k).trans (Nat.le_pow (by decide : 0 < 130))

private theorem accuracy_table_time {I : Type} {c : Ctx I} {n : I → ℕ}
    {a : I → Bool} {ε : I → ℚ} {w : ∀ i, Fin (n i) → ℚ} {B : ∀ i, Fin (n i) → Box ℚ}
    (h : Poly c (fun i => (n i,a i,ε i,List.ofFn (fun j => (B i j,w i j)))))
    (pos : ∀ i, 0 < ε i) (properR : ∀ i j, proper (rankBox (a i) (B i) j))
    (nn : ∀ i j, 0 ≤ w i j)
    (capacity : ∀ i, Lax610153.FastLift.width (accuracy (ε i)) ≤ n i →
      n i ^ Lax610153.FastLift.width (accuracy (ε i)) ≤ c.base i) :
    Scaled c (fun i => scans (n i) (Lax610153.FastLift.width (accuracy (ε i))))
      (fun i => Lax610153.FastTime.select (Lax610153.FastLift.width (accuracy (ε i))) (a i) (B i) (w i)) := by
  have pn := poly_fst h
  have pa := poly_fst (poly_snd h)
  have pe := poly_fst (poly_snd (poly_snd h))
  have pl := poly_snd (poly_snd (poly_snd h))
  have width := poly_fast_capped_width (k := fun i => accuracy (ε i)) pn (poly_rounded pn pe pos)
  exact capped_table_time_of_ranked_proper
    (poly_pair pn (poly_pair pa (poly_pair width pl))) properR nn
    (fun i => faster_width_large
      (show 0 < accuracy (ε i) from Nat.one_pos.trans_le (le_max_left _ _))) capacity

private structure FastInstance where
  n : ℕ
  error : ℚ
  touch : Bool
  boxes : Fin n → Box ℚ
  weights : Fin n → ℚ
  positive : 0 < error
  rankedProper : ∀ i, proper (rankBox touch boxes i)
  nonnegative : ∀ i, 0 ≤ weights i

private def FastInstance.length (i : FastInstance) := inputLength i.error i.boxes i.weights

private def FastInstance.tape (i : FastInstance) := input i.error i.touch i.boxes i.weights

private def fastInstanceBudget (i : FastInstance) :=
  Lax610153.FastLift.width (accuracy i.error)

private theorem fastInstanceBudget_large (i : FastInstance) :
    2 ≤ fastInstanceBudget i := faster_width_large (Nat.one_pos.trans_le (le_max_left _ _))

private def fastAccuracyContext : Ctx FastInstance where
  base := fun i => base i.n (fastInstanceBudget i) i.length
  tape := FastInstance.tape
  two i := le_trans (Nat.le_add_left 2 i.length) (base_large _ _ _ (fastInstanceBudget_large i))
  fits := by
    refine ⟨4,fun i => ?_⟩
    let b := base i.n (fastInstanceBudget i) i.length
    have small : i.length + 2 ≤ b := base_large _ _ _ (fastInstanceBudget_large i)
    refine (size_input _ _ _ _).trans ?_
    change 8 * i.length ≤ b ^ 4
    rw [show (4:ℕ) = 3+1 by rfl,pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 2 ≤ b) 3) (by omega)

private theorem fast_accuracy_uniform :
    ∃ (p : Prog) (k : ℕ), ∀ i : FastInstance, ∃ y,
      Rep (Lax610153.FastTime.select (fastInstanceBudget i) i.touch i.boxes i.weights) y ∧
        Eval p i.tape y (scans i.n (fastInstanceBudget i) * base i.n (fastInstanceBudget i) i.length ^ k) := by
  have read : Poly fastAccuracyContext (fun i =>
      (i.n,i.touch,i.error,List.ofFn (fun j => (i.boxes j,i.weights j)))) := by
    apply poly_change (poly_tape fastAccuracyContext)
    intro i t h
    change i.tape = t at h
    subst t
    exact input_code _ _ _ _
  exact accuracy_table_time (B:=FastInstance.boxes)
    (w:=FastInstance.weights) read FastInstance.positive
    FastInstance.rankedProper FastInstance.nonnegative
    (fun i h => base_room _ _ _ h)

/-- The same input format as §3, now with the §4 width evaluated on
the machine from the encoded accuracy. -/
theorem faster_rectangle_accuracy_machine_of_ranked_proper :
    ∃ (p : Code) (d : ℕ), 0 < d ∧
      ∀ {n : ℕ} (ε : ℚ) (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      0 < ε → (∀ i, proper (rankBox a B i)) → (∀ i, 0 ≤ w i) →
      let W := Lax610153.FastLift.width (accuracy ε)
      let fuel := Lax610153.BinaryTime.allowance d n W (inputLength ε B w)
      ∃ y t, Rep (Lax610153.FastTime.select W a B w) y ∧
        execute fuel p (initial (bits (input ε a B w))) = some (initial (bits y),t) ∧ t ≤ fuel := by
  obtain ⟨p,k,eval⟩ := fast_accuracy_uniform
  refine ⟨compile p,k+6,by omega,?_⟩
  intro n ε a B w pos ok nn W fuel
  let i : FastInstance := ⟨n,ε,a,B,w,pos,ok,nn⟩
  obtain ⟨y,rep,code⟩ := eval i
  obtain ⟨t,time,exec⟩ := stack_compile code
  have fit : t ≤ fuel := time.trans (absorb_compile n W i.length k (fastInstanceBudget_large i))
  exact ⟨y,t,rep,execute_ok exec fit,fit⟩

theorem faster_rectangle_accuracy_machine :
    ∃ (p : Code) (d : ℕ), 0 < d ∧
      ∀ {n : ℕ} (ε : ℚ) (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      0 < ε → (∀ i, proper (B i)) → (∀ i, 0 ≤ w i) →
      let W := Lax610153.FastLift.width (accuracy ε)
      let fuel := Lax610153.BinaryTime.allowance d n W (inputLength ε B w)
      ∃ y t, Rep (Lax610153.FastTime.select W a B w) y ∧
        execute fuel p (initial (bits (input ε a B w))) = some (initial (bits y),t) ∧ t ≤ fuel := by
  obtain ⟨p,d,hd,run⟩ := faster_rectangle_accuracy_machine_of_ranked_proper
  refine ⟨p,d,hd,?_⟩
  intro n ε a B w pos ok nn
  exact run ε a B w pos (rank_proper a B ok) nn

private theorem accuracy_header_time {n k d : ℕ} (B : Fin n → Box ℚ) (v : Fin n → ℚ)
    (hk : 0 < k) (hd : 0 < d) :
    let W := Lax610153.FastLift.width k
    Lax610153.BinaryTime.allowance d n W (inputLength (1/(k:ℚ)) B v) ≤
      (max n 2) ^ (2^((90000000000+3*d+1)*k*(Nat.log 2 k+1))) *
        (Lax610153.MainTime.instanceLength B v + 2)^d := by
  intro W
  refine (total_padded _ _ _ _ hd).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (move_header B v hk) d)).trans ?_)
  rw [mul_pow,← Nat.mul_assoc,← pow_mul,← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by omega)
  rw [Nat.mul_comm (k+4), ← Nat.mul_add, ← Nat.add_assoc]
  obtain ⟨kle,gap⟩ := fast_gap_lower k hk
  have gl : Lax610153.FastLift.gap k ≤ W := Nat.le_pow (by decide : 0 < 130)
  have growth := fast_exponent_absorbs (d:=3*d) hk (faster_rectangle_width_growth k hk)
  refine (Nat.mul_le_mul_left _ (show W+k+4 ≤ 3*(W+1) by omega)).trans ?_
  simpa only [W,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using growth

private theorem faster_rectangle_accuracy_time_with_validity
    (accept : Bool → Box ℚ → Prop)
    (valid : ∀ a B, accept a B → validBox a B)
    (geometry : ∀ k : ℕ, 0 < k → ∀ {n : ℕ} (a : Bool) (B : Fin n → Box ℚ),
      (∀ i, accept a (B i)) → ∀ w : Fin n → ℚ, (∀ i, 0 ≤ w i) →
      Structural (rankBox a B) (Lax610153.FastLift.width k) (frame n) w (1 / (k : ℚ))) :
    ∃ (p : Code) (C d : ℕ), 0 < C ∧ 0 < d ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      let k := ⌈1 / ε⌉₊
      let δ := 1 / (k : ℚ)
      let W := Lax610153.FastLift.width k
      ∀ {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      (∀ i, accept a (B i)) → (∀ i, 0 ≤ w i) →
      let S := Lax610153.FastTime.select W a B w
      let N := Lax610153.MainTime.instanceLength B w
      let fuel := Lax610153.BinaryTime.allowance d n W (inputLength δ B w)
      ∃ y t, Rep S y ∧ execute fuel p (initial (bits (input δ a B w))) = some (initial (bits y),t) ∧
        t ≤ (max n 2) ^ (2^(C*k*(Nat.log 2 k+1))) * (N+2)^d ∧
        Independent a B S ∧ ∀ U : Family n, Independent a B U →
          (1-ε) * (weight w U : ℝ) ≤ weight w S := by
  obtain ⟨p,d,hd,run⟩ := faster_rectangle_accuracy_machine_of_ranked_proper
  refine ⟨p,90000000000+3*d+1,d,by omega,hd,?_⟩
  intro ε pos small k δ W n a B w ok nn S N fuel
  have hk : 0 < k := (machine_rounding pos small).1
  have head : accuracy δ = k := on_header hk
  have loss : 0 < δ := by unfold δ; positivity
  have hv : ∀ i, validBox a (B i) := fun i => valid a (B i) (ok i)
  obtain ⟨y,t,rep,exec,time⟩ := run δ a B w loss (rank_proper_of_valid a B hv) nn
  rw [head] at rep exec time
  obtain ⟨ind,ratio⟩ := capped_rectangle_guarantee_of_valid W a B w hv nn δ loss (geometry k hk a B ok)
  refine ⟨y,t,rep,exec,time.trans (accuracy_header_time B w hk hd),ind,fun U hU => ?_⟩
  have err : (δ : ℝ) ≤ ε := by
    have h := (rounded_accuracy 1 Nat.one_pos ε pos).2
    rw [max_eq_right hk] at h
    simpa only [δ,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using h
  have retained : (1 - (δ:ℝ)) * (weight w U : ℝ) ≤ weight w S := by
    simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
      using (Rat.cast_le (K:=ℝ)).mpr (ratio U hU)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left err 1)
    (by exact_mod_cast Finset.sum_nonneg (fun i (_ : i ∈ U) => nn i))).trans retained

/-- The §4 binary-time conclusion with the usual accuracy header.
The only hypothesis left is the faster structural dissection bound. -/
theorem faster_rectangle_accuracy_time_of_dissection
    (geometry : ∀ k : ℕ, 0 < k → DissectionBound (1 / (k : ℚ)) (Lax610153.FastLift.width k)) :
    ∃ (p : Code) (C d : ℕ), 0 < C ∧ 0 < d ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      let k := ⌈1 / ε⌉₊
      let δ := 1 / (k : ℚ)
      let W := Lax610153.FastLift.width k
      ∀ {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      (∀ i, proper (B i)) → (∀ i, 0 ≤ w i) →
      let S := Lax610153.FastTime.select W a B w
      let N := Lax610153.MainTime.instanceLength B w
      let fuel := Lax610153.BinaryTime.allowance d n W (inputLength δ B w)
      ∃ y t, Rep S y ∧ execute fuel p (initial (bits (input δ a B w))) = some (initial (bits y),t) ∧
        t ≤ (max n 2) ^ (2^(C*k*(Nat.log 2 k+1))) * (N+2)^d ∧
        Independent a B S ∧ ∀ U : Family n, Independent a B U →
          (1-ε) * (weight w U : ℝ) ≤ weight w S := by
  refine faster_rectangle_accuracy_time_with_validity (fun _ => proper)
    (fun a B h => validBox_of_proper a h) ?_
  intro k hk n a B ok w nn
  exact geometry k hk a B ok w nn _ (ranked_frame a B)

/-- The same binary program accepts degenerate closed rectangles. -/
theorem faster_rectangle_accuracy_time_of_grid_dissection
    (geometry : ∀ k : ℕ, 0 < k → GridDissectionBound (1 / (k : ℚ)) (Lax610153.FastLift.width k)) :
    ∃ (p : Code) (C d : ℕ), 0 < C ∧ 0 < d ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      let k := ⌈1 / ε⌉₊
      let δ := 1 / (k : ℚ)
      let W := Lax610153.FastLift.width k
      ∀ {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      (∀ i, validBox a (B i)) → (∀ i, 0 ≤ w i) →
      let S := Lax610153.FastTime.select W a B w
      let N := Lax610153.MainTime.instanceLength B w
      let fuel := Lax610153.BinaryTime.allowance d n W (inputLength δ B w)
      ∃ y t, Rep S y ∧ execute fuel p (initial (bits (input δ a B w))) = some (initial (bits y),t) ∧
        t ≤ (max n 2) ^ (2^(C*k*(Nat.log 2 k+1))) * (N+2)^d ∧
        Independent a B S ∧ ∀ U : Family n, Independent a B U →
          (1-ε) * (weight w U : ℝ) ≤ weight w S := by
  refine faster_rectangle_accuracy_time_with_validity validBox (fun _ _ h => h) ?_
  intro k hk n a B ok w nn
  exact geometry k hk (rankBox a B) (rank_proper_of_valid a B ok) w nn _ (ranked_frame a B)

end Lax610153Proofs
