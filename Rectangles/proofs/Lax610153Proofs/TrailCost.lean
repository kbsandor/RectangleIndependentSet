import Lax610153.StripSchedule
import Lax610153Proofs.AcrossLevels

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Combs Lax610153.Spines Lax610153.Versions Lax610153.Levels
open Lax610153.MixedCost Lax610153.MixedUpdate Lax610153.RowAccounting Lax610153.StripSchedule
open scoped BigOperators

variable {ι α : Type} [DecidableEq ι] [LinearOrder α] {S : ι → Segment} {B : Cell}
variable {g : Rules ι} {m s d total : ℕ} {policy : Policy S B m s α}
variable {h k : Level S B m s} {X Y : Sheet m s} {ds : List ℕ}

private theorem full_factor_positive (m s k : ℕ) : 0 < fullFactor m s k := by
  have row : 0 < rowFactor m k := by unfold rowFactor; omega
  have level : 0 < levelFactor m s k := by unfold levelFactor; omega
  exact Nat.mul_pos row (Nat.mul_pos level (by decide))

private theorem follow_cost (advance : Advance g policy h d k) (step : followsLevel h k d X Y) :
    k.q.free ⊆ h.q.free ∧
    s * (∑ v, missingPairs k.book Y.layers v) ≤ s * (∑ v, missingPairs h.book X.layers v) +
      (4*s) * (h.q.free.card - k.q.free.card) + (s*m*64) * k.A.M.ncard ∧
    Q k.book Y ≤ fullFactor m s ((base s)^m) * (Q h.book X + k.A.M.ncard) := by
  have subset := (charge_level advance).1
  refine ⟨subset, ?_⟩
  rcases step with ⟨rfl, _, rfl⟩ | ⟨_, _, _, _, _, _, _, update, rows⟩
  · constructor
    · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    · exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (full_factor_positive ..))
  · have charge := update.charge
    rw [Finset.card_sdiff_of_subset subset] at charge
    exact ⟨charge, rows⟩

/-- The trail pays the insertion charge only at the level where teeth
leave the free family. Its row bound composes with the number of levels. -/
theorem trail_cost (tr : Trail g policy h X ds k Y total) :
    k.q.free ⊆ h.q.free ∧
    s * (∑ v, missingPairs k.book Y.layers v) ≤ s * (∑ v, missingPairs h.book X.layers v) +
      (4*s) * (h.q.free.card - k.q.free.card) + (s*m*64) * total ∧
    Q k.book Y ≤ (fullFactor m s ((base s)^m))^ds.length * (Q h.book X + total) := by
  induction tr with
  | nil => exact ⟨Finset.Subset.refl _, by simp⟩
  | @cons a b c W₁ W₂ W₃ d remaining t _ advance step _ ih =>
    obtain ⟨ab, first, firstRows⟩ := follow_cost advance step
    obtain ⟨bc, rest, restRows⟩ := ih
    refine ⟨Finset.Subset.trans bc ab, ?_, ?_⟩
    · have one := Finset.card_le_card ab
      have two := Finset.card_le_card bc
      have drop : a.q.free.card - c.q.free.card =
          a.q.free.card - b.q.free.card + (b.q.free.card - c.q.free.card) := by omega
      rw [drop, Nat.mul_add, Nat.mul_add]
      omega
    · let factor := fullFactor m s ((base s)^m)
      have charge : t ≤ factor * t := Nat.le_mul_of_pos_left _ (full_factor_positive ..)
      calc
        Q c.book W₃ ≤ factor^remaining.length * (Q b.book W₂ + t) := restRows
        _ ≤ factor^remaining.length * (factor * (Q a.book W₁ + b.A.M.ncard) + t) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right firstRows _)
        _ ≤ factor^remaining.length * (factor * (Q a.book W₁ + b.A.M.ncard + t)) := by
          rw [Nat.mul_add factor (Q a.book W₁ + b.A.M.ncard) t]
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_left charge _)
        _ = factor^(d :: remaining).length * (Q a.book W₁ + (b.A.M.ncard + t)) := by
          simp only [List.length_cons, pow_succ, Nat.mul_assoc, Nat.add_assoc]

/-- The same version index can be chosen for the whole trail. -/
theorem trail_best (hm : 0 < m) (init : Initial h.A h.book) (tr : Trail g policy h X ds k Y total) :
    ∃ v, (s*m) * missingPairs k.book Y.layers v ≤
      (4*s) * (h.q.free.card - k.q.free.card) + (s*m*64) * total := by
  obtain ⟨v, best⟩ := best_spent hm (missingPairs k.book Y.layers)
  have zero (v : Fin m) : missingPairs h.book X.layers v = 0 := by
    simp [missingPairs, init.rods]
  have bound := (trail_cost tr).2.1
  simp only [zero, Finset.sum_const_zero, Nat.mul_zero, Nat.zero_add] at bound
  exact ⟨v, by rw [Nat.mul_assoc]; exact (Nat.mul_le_mul_left _ best).trans bound⟩

end Lax610153Proofs
