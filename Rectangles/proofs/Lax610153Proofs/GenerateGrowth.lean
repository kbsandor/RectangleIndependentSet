import Lax610153.Tabulation
import Mathlib.Order.Interval.Finset.Nat

namespace Lax610153Proofs
open Lax610153.DynamicProgram Lax610153.Tabulation
open scoped BigOperators

/-- Group the generator's extensions by the cost of their first state.
Its budget bounds the number of distinct child families at every depth. -/
theorem generate_growth {n : ℕ} (D : Descriptions n) (a : ℕ)
    (pos : ∀ X ∈ states D, 0 < cost D X)
    (sizes : ∀ j, ((states D).filter (fun X => cost D X = j)).card ≤ a^j)
    (arith : ∀ B : ℕ, 1 + (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j)) ≤ (2*a)^B)
    (k B : ℕ) : (generate D k B).card ≤ (2*a)^B := by
  induction k generalizing B with
  | zero =>
    simp only [generate,Finset.card_singleton]
    exact (Nat.le_add_right _ _).trans (arith B)
  | succ k ih =>
    let S := (states D).filter fun X => cost D X ≤ B
    let children X := (generate D k (B - cost D X)).image (fun C => insert X C)
    have childBound (X : Lax610153.Definitions.Family n) :
        (children X).card ≤ (2*a)^(B-cost D X) :=
      Finset.card_image_le.trans (ih (B-cost D X))
    have allowed (X : Lax610153.Definitions.Family n) (inS : X ∈ S) :
        cost D X ∈ Finset.Icc 1 B := by
      obtain ⟨mem,budget⟩ := Finset.mem_filter.mp inS
      exact Finset.mem_Icc.mpr ⟨pos X mem,budget⟩
    have group :
        (∑ X ∈ S, (2*a)^(B-cost D X)) =
          ∑ j ∈ Finset.Icc 1 B, (S.filter (fun X => cost D X = j)).card * (2*a)^(B-j) := by
      calc
        _ = ∑ j ∈ Finset.Icc 1 B, ∑ X ∈ S.filter (fun X => cost D X = j), (2*a)^(B-cost D X) :=
          (Finset.sum_fiberwise_of_maps_to allowed (fun X => (2*a)^(B-cost D X))).symm
        _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have eq :
              (∑ X ∈ S.filter (fun X => cost D X = j), (2*a)^(B-cost D X)) =
                ∑ _X ∈ S.filter (fun X => cost D X = j), (2*a)^(B-j) := by
            refine Finset.sum_congr rfl fun X hx => ?_
            rw [(Finset.mem_filter.mp hx).2]
          rw [eq,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
    have subClass (j : ℕ) :
        S.filter (fun X => cost D X = j) ⊆ (states D).filter (fun X => cost D X = j) := by
      intro X hx
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mem).1,eq⟩
    have count :
        (∑ X ∈ S, (2*a)^(B-cost D X)) ≤ ∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j) := by
      rw [group]
      exact Finset.sum_le_sum fun j _ =>
        Nat.mul_le_mul_right _ ((Finset.card_le_card (subClass j)).trans (sizes j))
    change (insert ∅ (S.biUnion children)).card ≤ _
    calc
      _ ≤ (S.biUnion children).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ X ∈ S, (2*a)^(B-cost D X)) + 1 :=
        Nat.add_le_add_right (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum (fun X _ => childBound X))) 1
      _ ≤ (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j)) + 1 := Nat.add_le_add_right count 1
      _ ≤ (2*a)^B := by simpa only [Nat.add_comm] using arith B

end Lax610153Proofs
