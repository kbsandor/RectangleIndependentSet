import Lax610153Proofs.CountWindows
import Lax610153Proofs.AffectedWeight
import Lax610153Proofs.DyadicClasses

/-!
# A simultaneous choice of shell directions
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.ShellWindows Lax610153.AxisWindows
open scoped Classical
open Finset

/-- The windows on either axis have the specified length and belong
to the input family. -/
theorem axis_size {n : ℕ} (Q : Fin n → Box ℝ) (V : Family n) (t : ℕ) (v : Bool) :
    ∀ W ∈ perAxis Q V t v, W ⊆ V ∧ W.card = t := by
  intro W hW
  cases v <;> simp only [perAxis, Bool.false_eq_true, if_false, if_true, windows] at hW
  all_goals
    obtain ⟨sub, good⟩ := Finset.mem_filter.mp hW
    exact ⟨Finset.mem_powerset.mp sub, good.1⟩


/-- Each axis has at most two event states per shell and at most
`t` window offsets per event. -/
theorem shell_axis_count {n : ℕ} (Q : Fin n → Box ℝ) (V : Family n) (t : ℕ) (v : Bool)
    (ht : 0 < t) : (perAxis Q V t v).card ≤ 2 * V.card * t := by
  cases v
  · simpa only [perAxis, Bool.false_eq_true, if_false] using
      count_windows V (fun i => (Q i).y.lo) (fun i => (Q i).x.lo) (fun i => (Q i).x.hi) t ht
  · simpa only [perAxis, if_true] using
      count_windows V (fun i => (Q i).x.lo) (fun i => (Q i).y.lo) (fun i => (Q i).y.hi) t ht


private theorem weighted_union_le {α β : Type} [DecidableEq β] (A : Finset α)
    (E : α → Finset β) (w : β → ℝ) (nn : ∀ a ∈ A, ∀ i ∈ E a, 0 ≤ w i) :
    (∑ i ∈ A.biUnion E, w i) ≤ ∑ a ∈ A, ∑ i ∈ E a, w i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A outside ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert outside]
    have overlap : 0 ≤ ∑ i ∈ E a ∩ A.biUnion E, w i :=
      Finset.sum_nonneg fun i hi => nn a (Finset.mem_insert_self _ _) i (Finset.mem_inter.mp hi).1
    calc
      _ ≤ (∑ i ∈ E a ∪ A.biUnion E, w i) + ∑ i ∈ E a ∩ A.biUnion E, w i :=
        le_add_of_nonneg_right overlap
      _ = (∑ i ∈ E a, w i) + ∑ i ∈ A.biUnion E, w i := Finset.sum_union_inter
      _ ≤ _ := add_le_add le_rfl (ih fun b hb => nn b (Finset.mem_insert_of_mem hb))

/-- A single orientation has low total exceptional weight simultaneously
over the dyadic classes and the two directions. -/
theorem choose_directions {n : ℕ} (V : Family n) (Q : Fin n → Box ℝ)
    (w : Fin n → ℚ) (k : Fin n → ℤ)
    (dy : ∀ i ∈ V, (2 : ℚ)^k i ≤ w i ∧ w i < (2 : ℚ)^(k i + 1))
    (t : ℕ) (ht : 0 < t) (ρ : ℚ)
    (tail : 8 * (t : ℝ)^2 * Real.exp (-(t : ℝ)/8) ≤ (ρ : ℝ)) :
    ∃ b : Fin n → Bool, ∑ i ∈ exceptional Q V t k b, w i ≤ ρ * ∑ i ∈ V, w i := by
  let wr (i : Fin n) : ℝ := w i
  let cls (j : ℤ) := V.filter (fun i => k i = j)
  let hit (j : ℤ) (v : Bool) (b : Fin n → Bool) := affected (perAxis Q (cls j) t v) v b
  let cost (j : ℤ) (v : Bool) (b : Fin n → Bool) := ∑ i ∈ hit j v b, wr i
  let score (b : Fin n → Bool) := ∑ i ∈ exceptional Q V t k b, wr i
  let count : ℝ := (Finset.univ : Finset (Fin n → Bool)).card
  let coeff := 4 * (t : ℝ)^2 * Real.exp (-(t : ℝ)/8)
  have nonnegative (i : Fin n) (hi : i ∈ V) : 0 ≤ wr i := by
    have pos : (0 : ℚ) < (2 : ℚ)^k i := by positivity
    dsimp only [wr]
    exact_mod_cast (pos.le.trans (dy i hi).1)
  have comparable (j : ℤ) (i : Fin n) (hi : i ∈ cls j) (i' : Fin n) (hi' : i' ∈ cls j) :
      wr i ≤ 2 * wr i' := by
    obtain ⟨inV, same⟩ := Finset.mem_filter.mp hi
    obtain ⟨inV', same'⟩ := Finset.mem_filter.mp hi'
    have upper := (dy i inV).2
    rw [same, zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0), mul_comm] at upper
    have lower := (dy i' inV').1
    rw [same'] at lower
    dsimp only [wr]
    exact_mod_cast (upper.le.trans (mul_le_mul_of_nonneg_left lower (by norm_num : (0 : ℚ) ≤ 2)))
  have inside (j : ℤ) (v : Bool) (b : Fin n → Bool) : hit j v b ⊆ V := by
    intro i hi
    obtain ⟨W, hW, hiW⟩ := Finset.mem_biUnion.mp hi
    have own := (axis_size Q (cls j) t v W (Finset.mem_filter.mp hW).1).1 hiW
    exact (Finset.mem_filter.mp own).1
  have direction (j : ℤ) (v : Bool) :
      (∑ b : Fin n → Bool, cost j v b) ≤ count * coeff * (∑ i ∈ cls j, wr i) :=
    affected_weight (cls j) (perAxis Q (cls j) t v) v t (axis_size Q (cls j) t v)
      (shell_axis_count Q (cls j) t v ht) wr
      (fun i hi => nonnegative i (Finset.mem_filter.mp hi).1) (comparable j)
  have cover (b : Fin n → Bool) : score b ≤ ∑ j ∈ V.image k, ∑ v : Bool, cost j v b := by
    have oneClass (j : ℤ) :
        (∑ i ∈ Finset.univ.biUnion (fun v : Bool => hit j v b), wr i) ≤
          ∑ v : Bool, cost j v b :=
      weighted_union_le Finset.univ _ wr fun v _ i hi => nonnegative i (inside j v b hi)
    change (∑ i ∈ (V.image k).biUnion (fun j => Finset.univ.biUnion (fun v : Bool => hit j v b)), wr i)
      ≤ _
    exact (weighted_union_le _ _ wr (fun j _ i hi => by
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hi
      exact nonnegative i (inside j v b hv))).trans (Finset.sum_le_sum fun j _ => oneClass j)
  have sumNonnegative : 0 ≤ ∑ i ∈ V, wr i := Finset.sum_nonneg nonnegative
  have budget : (∑ b : Fin n → Bool, score b) ≤ count * ((ρ : ℝ) * ∑ i ∈ V, wr i) := by
    calc
      _ ≤ ∑ b : Fin n → Bool, ∑ j ∈ V.image k, ∑ v : Bool, cost j v b := Finset.sum_le_sum fun b _ => cover b
      _ = ∑ j ∈ V.image k, ∑ v : Bool, ∑ b : Fin n → Bool, cost j v b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ ≤ ∑ j ∈ V.image k, ∑ _v : Bool, count * coeff * (∑ i ∈ cls j, wr i) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun v _ => direction j v
      _ = ∑ j ∈ V.image k, (count * (2 * coeff)) * (∑ i ∈ cls j, wr i) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring
      _ = (count * (2 * coeff)) * ∑ i ∈ V, wr i := by
        rw [← Finset.mul_sum, sum_classes V k wr]
      _ ≤ _ := by
        have factor : 2 * coeff ≤ (ρ : ℝ) := by
          calc
            _ = 8 * (t : ℝ)^2 * Real.exp (-(t : ℝ)/8) := by dsimp [coeff]; ring
            _ ≤ _ := tail
        have countNonnegative : 0 ≤ count := Nat.cast_nonneg _
        rw [← mul_assoc count (ρ : ℝ)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left factor countNonnegative) sumNonnegative
  have chosen : ∃ b, score b ≤ (ρ : ℝ) * ∑ i ∈ V, wr i := by
    by_contra! no
    have strict := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun b _ => no b)
    exact (not_lt_of_ge budget) (by simpa only [count, Finset.sum_const, nsmul_eq_mul] using strict)
  obtain ⟨b, selected⟩ := chosen
  refine ⟨b, ?_⟩
  dsimp [score, wr] at selected
  exact_mod_cast selected

end Lax610153Proofs
