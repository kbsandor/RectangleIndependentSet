import Lax610153Proofs.OrbitMap
import Lax610153Proofs.OrbitSide
import Lax610153Proofs.OrbitLimits

namespace Lax610153Proofs

theorem backward_orbit (h : ℝ ≃o ℝ) (z : ℝ) (hz : h z < z) :
    ∃ f : ℤ → ℝ, f 0 = z ∧ (∀ i, f (i + 1) = h (f i)) ∧ StrictAnti f ∧
      (∀ i, h '' Set.Ioc (f (i + 1)) (f i) = Set.Ioc (f (i + 2)) (f (i + 1))) ∧
      (∀ i j, i ≠ j → Disjoint (Set.Ioc (f (i + 1)) (f i)) (Set.Ioc (f (j + 1)) (f j))) ∧
      (∀ x : ℝ, (∀ y ∈ Set.Icc (min z x) (max z x), h y ≠ y) ↔
        ∃ i : ℤ, x ∈ Set.Ioc (f (i + 1)) (f i)) := by
  have inverseMoves : z < h.symm z := by
    apply h.lt_iff_lt.mp
    simpa only [h.apply_symm_apply] using hz
  obtain ⟨g, origin, stepG, increasing, _, _⟩ := orbit_map h.symm z inverseMoves
  let f (i : ℤ) := g (-i)
  have step (i : ℤ) : f (i + 1) = h (f i) := by
    change g (-(i + 1)) = h (g (-i))
    have eq := stepG (-(i + 1))
    rw [show -(i + 1) + 1 = -i by omega] at eq
    rw [eq, h.apply_symm_apply]
  have decreasing : StrictAnti f := fun _ _ ij => increasing (neg_lt_neg ij)
  refine ⟨f, by simpa only [f, neg_zero] using origin, step, decreasing, ?_, ?_, ?_⟩
  · intro i
    rw [h.image_Ioc, ← step i, ← step (i + 1), show i + 1 + 1 = i + 2 by omega]
  · intro i j different
    apply Set.disjoint_left.mpr
    intro y hi hj
    rcases lt_or_gt_of_ne different with ij | ji
    · exact (not_lt_of_ge (hj.2.trans (decreasing.antitone (show i + 1 ≤ j by omega)))) hi.1
    · exact (not_lt_of_ge (hi.2.trans (decreasing.antitone (show j + 1 ≤ i by omega)))) hj.1
  · intro x
    constructor
    · intro away
      have inverseAway : ∀ y ∈ Set.Icc (min (g 0) x) (max (g 0) x), h.symm y ≠ y := by
        rw [origin]
        intro y hy fixed
        apply away y hy
        simpa only [h.apply_symm_apply] using (congrArg h fixed).symm
      obtain ⟨i, lower, upper⟩ := orbit_bracket h.symm g stepG increasing x inverseAway
      rcases lt_or_eq_of_le lower with lower | eq
      · refine ⟨-i - 1, ?_⟩
        change g (-(-i - 1 + 1)) < x ∧ x ≤ g (-(-i - 1))
        rw [show -(-i - 1 + 1) = i by omega, show -(-i - 1) = i + 1 by omega]
        exact ⟨lower, upper.le⟩
      · refine ⟨-i, ?_⟩
        change g (-(-i + 1)) < x ∧ x ≤ g (- -i)
        rw [show -(-i + 1) = i - 1 by omega, neg_neg, ← eq]
        exact ⟨increasing (by omega), le_rfl⟩
    · rintro ⟨i, hi⟩
      let j := -(i + 1)
      have bounds : g j < x ∧ x ≤ g (j + 1) := by
        rw [show j + 1 = -i by dsimp [j]; omega]
        exact hi
      have bracket : ∃ k : ℤ, x ∈ Set.Ico (g k) (g (k + 1)) := by
        rcases lt_or_eq_of_le bounds.2 with upper | eq
        · exact ⟨j, bounds.1.le, upper⟩
        · exact ⟨j + 1, eq.ge, eq.trans_lt (increasing (by omega))⟩
      obtain ⟨k, hk⟩ := bracket
      have invAvoids := (orbit_side h.symm g stepG increasing x k hk).2
      rw [origin] at invAvoids
      intro y hy fixed
      apply invAvoids y hy
      simpa only [h.symm_apply_apply] using (congrArg h.symm fixed).symm

end Lax610153Proofs
