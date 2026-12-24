import Lax610153Proofs.SearchBound
import Lax610153.WeightOperations
import Lax610153Proofs.BestOrder
import Lax610153Proofs.WeightedTheorem
import Lax610153Proofs.Contact

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.GridDescriptions
open Lax610153.DynamicProgram Lax610153.Tabulation Lax610153.WeightOperations
open Lax610153.WeightedAlgorithm

variable {n : ℕ} (w : Fin n → ℚ)

theorem weight_scan_eq (l : List (Family n)) :
    (scan w l).1 = best w l.toFinset := by
  induction l with
  | nil => simp [scan,best]
  | cons a l ih =>
    cases l with
    | nil => simp [scan,best_singleton]
    | cons b l =>
      have h : (b::l).toFinset.Nonempty := ⟨b,by simp⟩
      rw [scan, List.toFinset_cons, best_insert_nonempty w h]
      simp only [ih]

private theorem scan_order (F : Finset (Family n)) :
    (scan w (order F)).1 = best w F := by
  rw [weight_scan_eq]
  congr 1
  ext x
  simp [order]

private theorem family_size (S : Family n) : S.card ≤ n := by
  simpa using Finset.card_le_univ S

theorem weight_scan_bound (l : List (Family n)) :
    (scan w l).2 ≤ (2*n+1)*l.length := by
  induction l with
  | nil => simp [scan]
  | cons a l ih =>
    cases l with
    | nil => simp [scan]
    | cons b l =>
      rw [scan, List.length_cons,Nat.mul_succ]
      have := family_size (scan w (b::l)).1
      have := family_size a
      dsimp only
      omega

private theorem scan_order_bound (F : Finset (Family n)) :
    (scan w (order F)).2 ≤ (2*n+1)*F.card := by
  refine (weight_scan_bound w _).trans (Nat.mul_le_mul_left _ ?_)
  simpa only [order,List.length_map,Finset.length_sort] using
    (Finset.card_image_le (f:=fun X : Family n => X.sort (· ≤ ·)) (s:=F))

variable (D : Descriptions n) (W : ℕ) (G : SimpleGraph (Fin n))
  [DecidableRel G.Adj]

private theorem fill_eq (T : Table n) (X : Family n) :
    (fill D W G w T X).1 = entry D W G w T X :=
  scan_order w _

private theorem layers_eq (k : ℕ) : (layers D W G w k).1 = table D W G w k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [layers, table, fill_eq, ih]

/-- The counted computation on integral weights selects exactly the output
of the original table, including its deterministic tie breaking. -/
theorem weighted_search_eq (v : Fin n → ℕ) (a : Bool) (B : Fin n → Box ℚ) :
    (search W (fun i => (v i : ℚ)) a B).1 =
      Lax610153.FastTime.select W a B (fun i => (v i : ℚ)) := by
  have eq : cleared (fun i => (v i : ℚ)) = fun i => (v i : ℚ) := by
    funext i
    rw [(clears_denominators _).2.2.1 i]
    simp [commonDen]
  by_cases small : n < W <;>
    simp only [search,Lax610153.FastTime.select,eq,run,small,if_true,if_false,
      scan_order,exhaustive,fill_eq,layers_eq]

private theorem fill_bound {A : ℕ} (h : (generate D (states D).card W).card ≤ A)
    (T : Table n) (X : Family n) :
    (fill D W G w T X).2 ≤ (2*n+1)*(n+A) := by
  refine (scan_order_bound w _).trans (Nat.mul_le_mul_left _ ?_)
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add (Finset.card_image_le.trans (family_size X))
    (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans h))

private theorem layers_bound {A : ℕ} (h : (generate D (states D).card W).card ≤ A)
    (num : (states D).card ≤ A) (k : ℕ) :
    (layers D W G w k).2 ≤ k * (A * ((2*n+1)*(n+A))) := by
  induction k with
  | zero => simp [layers]
  | succ k ih =>
    rw [layers,Nat.succ_mul]
    refine Nat.add_le_add ih ?_
    let S := (states D).filter (fun X => X.card = k+1)
    have size : S.card ≤ A := (Finset.card_filter_le _ _).trans num
    apply le_trans _ (Nat.mul_le_mul_right _ size)
    rw [← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun X _ => fill_bound w D W G h _ X

private theorem total_bound (large : 2 ≤ n) (pos : 0 < W) :
    let A := n^(13*W)
    (n+1) * (A * ((2*n+1)*(n+A))) ≤ n^(26*(W+1)) := by
  intro A
  have h : n ≤ A := Nat.le_pow (by omega)
  have h1 : n+1 ≤ n^2 := by nlinarith
  have h2 : 2*n+1 ≤ n^3 := by nlinarith [Nat.mul_le_mul_left n h1]
  have h3 : n+A ≤ n*A := by nlinarith
  refine (Nat.mul_le_mul h1 (Nat.mul_le_mul_left A (Nat.mul_le_mul h2 h3))).trans ?_
  unfold A
  rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- No bit-length term occurs in the addition and comparison count. -/
theorem weighted_search_bound (large : 2 ≤ n) (pos : 0 < W)
    (a : Bool) (B : Fin n → Box ℚ) (ok : ∀ i, validBox a (B i)) :
    (search W w a B).2 ≤ n^(26*(W+1)) := by
  let A := n^(13*W)
  have enough : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have final := total_bound (n:=n) W large pos
  let R := rankBox a B
  let D := enumerate R W
  let t := (2*n+1)*(n+A)
  have big : t ≤ A*t := Nat.le_mul_of_pos_left _ enough
  have last : A*t ≤ n^(26*(W+1)) := (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans final
  unfold search
  dsimp only
  split
  · rename_i small
    refine (scan_order_bound w _).trans (le_trans (b:=t) ?_ (big.trans last))
    apply Nat.mul_le_mul_left
    apply (Finset.card_filter_le _ _).trans
    rw [Finset.card_powerset, Finset.card_univ,Fintype.card_fin]
    exact (Nat.pow_le_pow_left large _).trans
      ((Nat.pow_le_pow_right (show 0 < n by omega) (show n ≤ 13*W by omega)).trans
        (Nat.le_add_left A n))
  · have size := all_states_growth R large W
    have cand := candidates_bound R (rank_proper_of_valid a B ok) large W (states D).card W
    have rows := layers_bound w D W (graph R) cand size (n-1)
    have root := fill_bound w D W (graph R) cand (layers D W (graph R) w (n-1)).1 Finset.univ
    refine (Nat.add_le_add rows (root.trans big)).trans ?_
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ (show n-1+1 ≤ n+1 by omega)).trans final

end Lax610153Proofs
