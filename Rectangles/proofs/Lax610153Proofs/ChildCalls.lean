import Lax610153.SearchCounts
import Lax610153Proofs.CompositionBound
import Lax610153Proofs.StateGrowth
import Lax610153Proofs.StatePositive

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.DynamicProgram
open Lax610153.SearchCounts Lax610153.GridDescriptions
open scoped BigOperators

private theorem child_calls_by_cost {n : ℕ} (D : Descriptions n) (a : ℕ) (ha : 1 ≤ a)
    (pos : ∀ X ∈ states D, 0 < cost D X)
    (sizes : ∀ j, ((states D).filter (fun X => cost D X = j)).card ≤ a^j)
    (k B : ℕ) : (childTree D k B).2 ≤ (2*a)^B := by
  induction k generalizing B with
  | zero =>
    simp only [childTree]
    exact (Nat.le_add_right _ _).trans (composition_bound a ha B)
  | succ k ih =>
    let S := (states D).filter fun X => cost D X ≤ B
    let layer (j : ℕ) := S.filter fun X => cost D X = j
    have allowed (X : Family n) (inS : X ∈ S) : cost D X ∈ Finset.Icc 1 B := by
      obtain ⟨mem,budget⟩ := Finset.mem_filter.mp inS
      exact Finset.mem_Icc.mpr ⟨pos X mem,budget⟩
    have classSize (j : ℕ) : (layer j).card ≤ a^j := by
      refine (Finset.card_le_card ?_).trans (sizes j)
      intro X hx
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mem).1,eq⟩
    have grouped (j : ℕ) :
        (∑ X ∈ layer j, (2*a)^(B-cost D X)) ≤ a^j*(2*a)^(B-j) := by
      calc
        _ = ∑ _X ∈ layer j, (2*a)^(B-j) := by
          refine Finset.sum_congr rfl fun X hx => ?_
          rw [(Finset.mem_filter.mp hx).2]
        _ = (layer j).card * (2*a)^(B-j) := by
          rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
        _ ≤ _ := Nat.mul_le_mul_right _ (classSize j)
    change 1 + (∑ X ∈ S, (childTree D k (B-cost D X)).2) ≤ _
    calc
      _ ≤ 1 + (∑ X ∈ S, (2*a)^(B-cost D X)) :=
        Nat.add_le_add_left (Finset.sum_le_sum fun X _ => ih (B-cost D X)) 1
      _ = 1 + (∑ j ∈ Finset.Icc 1 B, ∑ X ∈ layer j, (2*a)^(B-cost D X)) :=
        congrArg (1 + ·) (Finset.sum_fiberwise_of_maps_to allowed _).symm
      _ ≤ 1 + (∑ j ∈ Finset.Icc 1 B, a^j*(2*a)^(B-j)) :=
        Nat.add_le_add_left (Finset.sum_le_sum fun j _ => grouped j) 1
      _ ≤ _ := composition_bound a ha B

/-- Before merging equal outputs, generating child families makes at
most the stated number of recursive calls at any depth. -/
theorem child_calls {n : ℕ} (R : Fin n → Box ℕ) (ok : ∀ i, proper (R i))
    (large : 2 ≤ n) (W k B : ℕ) : (childTree (enumerate R W) k B).2 ≤ n^(13*B) := by
  have ha : 1 ≤ n^12 := pow_pos (by omega : 0 < n) 12
  have sizes (j : ℕ) :
      ((states (enumerate R W)).filter (fun X => cost (enumerate R W) X = j)).card ≤ (n^12)^j := by
    rw [← pow_mul]
    exact states_growth R large W j
  exact (child_calls_by_cost (enumerate R W) (n^12) ha (states_positive R ok W) sizes k B).trans
    (transitions_power large B)

end Lax610153Proofs
