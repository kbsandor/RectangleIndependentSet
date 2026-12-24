import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# An increasing two-sided orbit brackets each target in its fixed-point-free interval
-/

namespace Lax610153Proofs

theorem orbit_bracket (h : ℝ ≃o ℝ) (f : ℤ → ℝ) (step : ∀ i, f (i + 1) = h (f i))
    (inc : StrictMono f) (x : ℝ)
    (away : ∀ y ∈ Set.Icc (min (f 0) x) (max (f 0) x), h y ≠ y) :
    ∃ i : ℤ, f i ≤ x ∧ x < f (i + 1) := by
  let orbit := Set.range f
  have nonempty : orbit.Nonempty := ⟨f 0, ⟨0, rfl⟩⟩
  have same : h '' orbit = orbit := by
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i + 1, step i⟩
    · rintro ⟨i, rfl⟩
      refine ⟨f (i - 1), ⟨i - 1, rfl⟩, ?_⟩
      simpa only [sub_add_cancel] using (step (i - 1)).symm
  have above : ∃ i : ℤ, x < f i := by
    by_contra hn
    have ub : x ∈ upperBounds orbit := by
      rintro _ ⟨i, rfl⟩
      exact le_of_not_gt fun gt => hn ⟨i, gt⟩
    have bdd : BddAbove orbit := ⟨x, ub⟩
    have fixed : h (sSup orbit) = sSup orbit := by
      rw [h.map_csSup' nonempty bdd, same]
    exact (away (sSup orbit) ⟨(min_le_left _ _).trans (le_csSup bdd ⟨0, rfl⟩),
      (csSup_le nonempty ub).trans (le_max_right _ _)⟩) fixed
  have below : ∃ i : ℤ, f i ≤ x := by
    by_contra hn
    have lb : x ∈ lowerBounds orbit := by
      rintro _ ⟨i, rfl⟩
      exact le_of_lt (lt_of_not_ge fun le => hn ⟨i, le⟩)
    have bdd : BddBelow orbit := ⟨x, lb⟩
    have fixed : h (sInf orbit) = sInf orbit := by
      rw [h.map_csInf' nonempty bdd, same]
    exact (away (sInf orbit) ⟨(min_le_right _ _).trans (le_csInf nonempty lb),
      (csInf_le bdd ⟨0, rfl⟩).trans (le_max_left _ _)⟩) fixed
  obtain ⟨j, hj⟩ := above
  have upper : ∃ j : ℤ, ∀ i : ℤ, f i ≤ x → i ≤ j :=
    ⟨j, fun i hi => le_of_not_gt fun ji => (hj.trans (inc ji)).not_ge hi⟩
  obtain ⟨i, hi, greatest⟩ := Int.exists_greatest_of_bdd upper below
  refine ⟨i, hi, lt_of_not_ge fun later => ?_⟩
  exact (lt_add_of_pos_right i Int.zero_lt_one).not_ge (greatest (i + 1) later)

end Lax610153Proofs
