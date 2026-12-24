import Mathlib.Algebra.Group.End
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.OrderIso

namespace Lax610153Proofs

theorem orbit_map (h : ℝ ≃o ℝ) (z : ℝ) (hz : z < h z) :
    ∃ f : ℤ → ℝ, f 0 = z ∧ (∀ i, f (i + 1) = h (f i)) ∧ StrictMono f ∧
      (∀ i, h '' Set.Ico (f i) (f (i + 1)) = Set.Ico (f (i + 1)) (f (i + 2))) ∧
      (∀ i j, i ≠ j → Disjoint (Set.Ico (f i) (f (i + 1))) (Set.Ico (f j) (f (j + 1)))) := by
  let f (i : ℤ) := (h.toEquiv ^ i) z
  have origin : f 0 = z := by simp [f]
  have step (i : ℤ) : f (i + 1) = h (f i) := by
    change (h.toEquiv ^ (i + 1)) z = h ((h.toEquiv ^ i) z)
    rw [add_comm i 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rfl
  have grows (i : ℤ) : f i < h (f i) := by
    refine Int.induction_on i ?_ ?_ ?_
    · rwa [origin]
    · intro n ih
      rw [step]
      exact h.strictMono ih
    · intro n ih
      have eq : h (f (-(n : ℤ) - 1)) = f (-(n : ℤ)) := by
        rw [← step, show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega]
      apply h.lt_iff_lt.mp
      rw [eq]
      exact ih
  have ordered : StrictMono f :=
    strictMono_int_of_lt_succ (fun i => (step i).symm ▸ grows i)
  refine ⟨f, origin, step, ordered, ?_, ?_⟩
  · intro i
    rw [h.image_Ico, ← step i, ← step (i + 1), show i + 1 + 1 = i + 2 by omega]
  · intro i j different
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne different with ij | ji
    · exact (not_lt_of_ge ((ordered.monotone (show i + 1 ≤ j by omega)).trans hy.1)) hx.2
    · exact (not_lt_of_ge ((ordered.monotone (show j + 1 ≤ i by omega)).trans hx.1)) hy.2

end Lax610153Proofs
