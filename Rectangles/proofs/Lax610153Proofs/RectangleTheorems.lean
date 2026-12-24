import Lax610153.RectangleTheorems
import Lax610153Proofs.ClosedTheorems
import Lax610153Proofs.SegmentDissection
import Lax610153Proofs.WeightOperations
import Lax610153Proofs.WeightStages

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.FastLift
open Lax610153.RectangleTheorems Lax263307.WeightedIndependentSet

private theorem accuracy_index {ε : ℝ} (pos : 0 < ε) (lt : ε < 1) :
    2 ≤ ⌈1/ε⌉₊ ∧ 1 / (⌈1/ε⌉₊ : ℝ) ≤ ε := by
  have lo : (1 : ℝ) < 1/ε := (lt_div_iff₀ pos).mpr (by simpa using lt)
  have h : (1:ℝ) < (⌈1/ε⌉₊ : ℝ) := lo.trans_le (Nat.le_ceil _)
  have hk : 1 < ⌈1/ε⌉₊ := by exact_mod_cast h
  refine ⟨hk,?_⟩
  simpa only [max_eq_right hk.le] using (rounded_accuracy 1 (by decide) ε pos).2

/-- Theorem 2.1 for a ranked family, with a single-exponential width
independent of the family and frame. -/
theorem rectangle_dissection : DissectionAfterRanking := by
  refine ⟨2*90000000000,?_⟩
  intro ε pos lt k
  obtain ⟨hk,he⟩ := accuracy_index pos lt
  have kp : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk
  refine ⟨width k,single_exponential hk (fast_width_growth k kp),?_⟩
  intro n a B w ok nn F frame U ind
  obtain ⟨T,sub,bound,tree⟩ := faster_dissection_grid k kp (rankBox a B)
    (rank_proper_of_valid a B ok) w nn F frame U ((independent_iff_of_valid a B ok U).mp ind)
  refine ⟨T,sub,?_,tree⟩
  have hn : 0 ≤ weight w U := Finset.sum_nonneg fun i _ => nn i
  have hc := (Rat.cast_le (K := ℝ)).mpr bound
  push_cast at hc
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left he 1)
    (Rat.cast_nonneg.mpr hn)).trans hc

/-- Theorem 1.1, including the weight-operation part of its cost. The
binary machine running-time bound is in faster_rectangle_time_of_valid. -/
theorem rectangle_approximation : Approximation := by
  obtain ⟨_,_,_,_,_,run⟩ := faster_rectangle_time_of_valid
  refine ⟨2*(90000000000+26+1),?_⟩
  intro ε pos lt k n a B w ok v S counted
  have hk : 2 ≤ k := (accuracy_index pos lt).1
  have kp : 0 < k := by omega
  have nn : ∀ i, 0 ≤ v i := fun i => Nat.cast_nonneg _
  obtain ⟨_,_,_,_,_,ind,quality⟩ := run ε pos lt a B v ok nn
  refine ⟨?_,ind,quality,fun large => ?_⟩
  · unfold S
    rw [faster_rectangles_eq, on_header kp]
    exact weighted_search_eq (width k) w a B
  · have wp : 0 < width k := pow_pos (lt_of_lt_of_le (by decide) (fast_gap_lower k kp).2) _
    refine (weighted_search_bound v (width k) large wp a B ok).trans ?_
    exact Nat.pow_le_pow_right (by omega) (single_exponential hk
      (fast_exponent_absorbs (d:=26) kp (fast_width_growth k kp)))

open Lax610153.WeightStages Lax610153.GridDescriptions

private theorem combine_stage_costs {n W u v w a e : ℕ} (large : 2 ≤ n)
    (h₁ : u ≤ n^((a+33)*(W+1))) (h₂ : v ≤ n^((13+e)*W+3))
    (h₃ : w ≤ n^(26*(W+1))) :
    u + v + w ≤ n^((a+e+35)*(W+1)) := by
  let D := a+e+33
  have pos : 0 < n := by omega
  have hu : u ≤ n^(D*(W+1)) :=
    h₁.trans (Nat.pow_le_pow_right pos (Nat.mul_le_mul_right _ (by unfold D; omega)))
  have hv : v ≤ n^(D*(W+1)) := by
    refine h₂.trans (Nat.pow_le_pow_right pos ?_)
    have le : (13+e)*W ≤ D*W := Nat.mul_le_mul_right W (by unfold D; omega)
    rw [Nat.mul_succ]
    unfold D at *
    omega
  have hw : w ≤ n^(D*(W+1)) :=
    h₃.trans (Nat.pow_le_pow_right pos (Nat.mul_le_mul_right _ (by unfold D; omega)))
  calc
    _ ≤ n^(D*(W+1))*3 := by omega
    _ ≤ n^(D*(W+1))*n^2 :=
      Nat.mul_le_mul_left _ ((by decide : 3 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_left large _))
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right pos
      unfold D
      rw [show a+e+35 = a+e+33+2 by omega,Nat.add_mul (a+e+33) 2]
      omega

/-- A common exponent for the stage and control allowances and the
actual count of weight operations. The five fixed exponents concern
the weight-free stages only. -/
theorem staged_operations_bound (a b c d e : ℕ) :
    ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k →
      ∀ {n : ℕ}, 2 ≤ n → ∀ (touch : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      (∀ i, validBox touch (B i)) →
      let W := width k
      let R := rankBox touch B
      stageAllowance R W a b c d +
        ((n-1)+tableStageCount (enumerate R W))*n^(e*W) +
        (Lax610153.WeightOperations.search W w touch B).2 ≤ n^(2^(C*k*Nat.log 2 k)) := by
  refine ⟨2*(90000000000+(a+b+c+d+e+35)+1),?_⟩
  intro k hk n large touch B w ok W R
  have kp : 0 < k := by omega
  have wp : 0 < W := pow_pos (lt_of_lt_of_le (by decide) (fast_gap_lower k kp).2) _
  have total := combine_stage_costs large
    (rectangle_stage_allowance_bound R W a b c d large wp)
    (rectangle_control_allowance_bound R W e large)
    (weighted_search_bound w W large wp touch B ok)
  exact total.trans (Nat.pow_le_pow_right (by omega) (single_exponential hk
    (fast_exponent_absorbs (d:=a+b+c+d+e+35) kp (fast_width_growth k kp))))

open Lax610153.BitTree Lax610153.Computing Lax610153.Tabulation
open Lax610153.DynamicProgram

/-- A binary stage, including size bounds for both its tapes. -/
def StageTime {A B : Type} [Data A] [Data B] (p : Prog) (ticks : ℕ) (x : A) (y : B) : Prop :=
  ∀ t, Rep x t → ∃ out, Rep y out ∧ Eval p t out ticks ∧
    Lax610153.BitTree.size t + Lax610153.BitTree.size out ≤ 2*ticks

private theorem certify_stage {A B : Type} [Data A] [Data B] {p : Prog}
    {ticks : ℕ} {x : A} {y : B}
    (run : ∀ t, Rep x t → ∃ out, Rep y out ∧ Eval p t out ticks) :
    StageTime p ticks x y := by
  intro t rep
  obtain ⟨out,code,exec⟩ := run t rep
  exact ⟨out,code,exec,stage_tape_read_write_bound exec⟩

set_option maxHeartbeats 1000000 in
/-- Uniform programs for the five grid stages of Theorem 1.1. The
allowance charges every row including the root, or every mask in the
exhaustive branch. It includes the actual weight-operation count.
Stage tapes are specified through their representations. -/
theorem rectangle_stage_programs :
    ∃ (rank row mask choose control : Prog) (a b c d e C : ℕ),
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      let k := ⌈1/ε⌉₊
      let W := width k
      ∀ {n : ℕ}, 2 ≤ n → ∀ (touch : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℕ),
      (∀ i, validBox touch (B i)) → (∀ i, smallGridBox n (B i)) →
      let v := fun i => (w i : ℚ)
      let R := rankBox touch B
      let D := enumerate R W
      let run := Lax610153.WeightOperations.search W v touch B
      run.1 = Lax610153.Faster.rectangles (1/(k : ℚ)) touch B v ∧
      Independent touch B run.1 ∧
      (∀ U : Family n, Independent touch B U → (1-ε)*(weight v U : ℝ) ≤ weight v run.1) ∧
      StageTime rank (n^a) (rankInput touch B) (List.ofFn R) ∧
      (∀ X Y : Family n, ∀ lt eq : Bool,
        StageTime choose (n^d) (choiceInput X Y lt eq) (choiceOutput X Y lt eq)) ∧
      (n < W → ∀ j < 2^n, StageTime mask (n^c) (maskInput R j) (maskOutput R j)) ∧
      (W ≤ n → ∀ j (X : Family n),
        let prior := table D W (graph R) v j
        StageTime row (n^(b*W)) (tableInput W R prior X) (tableOutput W R prior X)) ∧
      (W ≤ n → ∀ (prior : Table n) (X : Family n) (j : ℕ) (winner : Family n),
        prior.card ≤ n^(13*W) → j ≤ n →
        StageTime control (n^(e*W)) (controlInput W R prior X j winner)
          (controlOutput W R prior X j winner)) ∧
      stageAllowance R W a b c d + ((n-1)+tableStageCount D)*n^(e*W) + run.2 ≤
        n^(2^(C*k*Nat.log 2 k)) := by
  obtain ⟨rank,a,rr⟩ := rectangle_ranking_stage_time
  obtain ⟨row,b,rt⟩ := rectangle_table_stages_time
  obtain ⟨mask,c,rm⟩ := rectangle_mask_stage_time
  obtain ⟨choose,d,rc⟩ := rectangle_choice_stage_time
  obtain ⟨control,e,rl⟩ := rectangle_table_control_time
  obtain ⟨C,cost⟩ := staged_operations_bound a b c d e
  obtain ⟨_,approx⟩ := rectangle_approximation
  refine ⟨rank,row,mask,choose,control,a,b,c,d,e,C,?_⟩
  intro ε pos lt k W n large touch B w ok grid v R D run
  have hk : 2 ≤ k := (accuracy_index pos lt).1
  have kp : 0 < k := by omega
  have wp : 0 < W := pow_pos (lt_of_lt_of_le (by decide) (fast_gap_lower k kp).2) _
  have coords := rankBox_has_ranked_coordinates touch B
  have good := rank_proper_of_valid touch B ok
  obtain ⟨eq,ind,quality,_⟩ := approx ε pos lt touch B w ok
  refine ⟨eq,eq.symm ▸ ind,?_,?_,?_,?_,?_,?_,cost k hk large touch B v ok⟩
  · intro U h
    have same : run.1 = Lax610153.Faster.rectangles (1/(k : ℚ)) touch B v := eq
    rw [same]
    exact quality U h
  · exact certify_stage fun t rep => rr touch B t rep large grid
  · exact fun X Y l q => certify_stage fun t rep => rc X Y l q t rep large
  · exact fun _ j h => certify_stage fun t rep => rm R j t rep large coords h
  · intro cap j X prior
    have bound : prior.card ≤ n^(13*W) :=
      (previous_table_card_bound D W R v j).trans (all_states_growth R large W)
    exact certify_stage fun t rep => rt W R prior X t rep large wp cap good coords bound
  · intro cap prior X j winner bound hj
    apply certify_stage
    intro t rep
    obtain ⟨s,_,hs,_,_⟩ := (id rep)
    exact rl W R prior X j winner s t hs rep large wp cap good coords bound hj

end Lax610153Proofs
