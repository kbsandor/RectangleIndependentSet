import Lax610153.CellGrid
import Mathlib.Tactic.Ring

/-!
# Discrete flux through a finite set of grid cells
-/

namespace Lax610153Proofs

open Lax610153.CellGrid

private def northShift : Site ≃ Site where
  toFun := north
  invFun p := (p.1, p.2 - 1)
  left_inv p := by simp [north]
  right_inv p := by simp [north]

private def eastShift : Site ≃ Site where
  toFun := east
  invFun p := (p.1 - 1, p.2)
  left_inv p := by simp [east]
  right_inv p := by simp [east]

private theorem edge_flux_sum (W : Finset Site) (advance : Site ≃ Site) (f : Site → ℤ) :
    (∑ p ∈ W, (f p - f (advance p))) =
      ∑ p ∈ W, ((if advance.symm p ∈ W then 0 else f p) -
        (if advance p ∈ W then 0 else f (advance p))) := by
  have reindex :
      (∑ p ∈ W.filter (fun p => advance p ∈ W), f (advance p)) =
        ∑ p ∈ W.filter (fun p => advance.symm p ∈ W), f p := by
    refine Finset.sum_bij (fun p _ => advance p) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨here, there⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨there, by simpa only [Equiv.symm_apply_apply] using here⟩
    · exact fun p _ q _ eq => advance.injective eq
    · intro q hq
      obtain ⟨there, here⟩ := Finset.mem_filter.mp hq
      exact ⟨advance.symm q, Finset.mem_filter.mpr
        ⟨here, by simpa only [Equiv.apply_symm_apply] using there⟩, advance.apply_symm_apply q⟩
    · exact fun _ _ => rfl
  let interiorTerm (p : Site) := (if advance.symm p ∈ W then f p else 0) -
    (if advance p ∈ W then f (advance p) else 0)
  let boundaryTerm (p : Site) := (if advance.symm p ∈ W then 0 else f p) -
    (if advance p ∈ W then 0 else f (advance p))
  have cancel : (∑ p ∈ W, interiorTerm p) = 0 := by
    dsimp only [interiorTerm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, reindex, sub_self]
  calc
    _ = ∑ p ∈ W, (interiorTerm p + boundaryTerm p) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases before : advance.symm p ∈ W <;> by_cases after : advance p ∈ W <;>
        simp only [interiorTerm, boundaryTerm, before, after, if_true, if_false] <;> ring
    _ = _ := by rw [Finset.sum_add_distrib, cancel, zero_add]

/-- In the sum around all cells, the two incidences of each interior
edge cancel. The remaining terms are exactly the oriented boundary. -/
theorem grid_flux (W : Finset Site) (h v : Site → ℤ) :
    (∑ p ∈ W, (h p + v (east p) - h (north p) - v p)) =
      (∑ p ∈ W, ((if (p.1, p.2 - 1) ∈ W then 0 else h p) -
        (if north p ∈ W then 0 else h (north p)))) +
      (∑ p ∈ W, ((if east p ∈ W then 0 else v (east p)) -
        (if (p.1 - 1, p.2) ∈ W then 0 else v p))) := by
  have horizontal :
      (∑ p ∈ W, (h p - h (north p))) =
        ∑ p ∈ W, ((if (p.1, p.2 - 1) ∈ W then 0 else h p) -
          (if north p ∈ W then 0 else h (north p))) :=
    edge_flux_sum W northShift h
  have east_flux :
      (∑ p ∈ W, (v p - v (east p))) =
        ∑ p ∈ W, ((if (p.1 - 1, p.2) ∈ W then 0 else v p) -
          (if east p ∈ W then 0 else v (east p))) :=
    edge_flux_sum W eastShift v
  have vertical :
      (∑ p ∈ W, (v (east p) - v p)) =
        ∑ p ∈ W, ((if east p ∈ W then 0 else v (east p)) -
          (if (p.1 - 1, p.2) ∈ W then 0 else v p)) := by
    simpa only [← Finset.sum_neg_distrib, neg_sub] using congrArg Neg.neg east_flux
  calc
    _ = (∑ p ∈ W, (h p - h (north p))) + (∑ p ∈ W, (v (east p) - v p)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    _ = _ := congrArg₂ (· + ·) horizontal vertical

private theorem edge_flux_congr (W : Finset Site) (advance : Site ≃ Site) (f g : Site → ℤ)
    (boundary : ∀ p, ¬ (p ∈ W ↔ advance.symm p ∈ W) → f p = g p) :
    (∑ p ∈ W, (f p - f (advance p))) = ∑ p ∈ W, (g p - g (advance p)) := by
  rw [edge_flux_sum W advance f, edge_flux_sum W advance g]
  apply Finset.sum_congr rfl
  intro p hp
  have entering : (if advance.symm p ∈ W then 0 else f p) =
      (if advance.symm p ∈ W then 0 else g p) := by
    by_cases before : advance.symm p ∈ W
    · simp [before]
    · simp only [before, if_false]
      exact boundary p (fun eq => before (eq.mp hp))
  have leaving : (if advance p ∈ W then 0 else f (advance p)) =
      (if advance p ∈ W then 0 else g (advance p)) := by
    by_cases after : advance p ∈ W
    · simp [after]
    · simp only [after, if_false]
      exact boundary (advance p) (fun eq => after (eq.mpr (by simpa only [Equiv.symm_apply_apply] using hp)))
  rw [entering, leaving]

/-- Altering the oriented boundary edge labels by potential differences
preserves the total flux. No agreement is required on interior edges. -/
theorem flux_congr (W : Finset Site) (h v h' v' φ : Site → ℤ)
    (horizontal : ∀ p, ¬ (p ∈ W ↔ (p.1, p.2 - 1) ∈ W) →
      h p - h' p = φ (east p) - φ p)
    (vertical : ∀ p, ¬ (p ∈ W ↔ (p.1 - 1, p.2) ∈ W) →
      v p - v' p = φ (north p) - φ p) :
    (∑ p ∈ W, (h p + v (east p) - h (north p) - v p)) =
      ∑ p ∈ W, (h' p + v' (east p) - h' (north p) - v' p) := by
  apply sub_eq_zero.mp
  calc
    _ = (∑ p ∈ W, ((h p - h' p) - (h (north p) - h' (north p)))) -
        (∑ p ∈ W, ((v p - v' p) - (v (east p) - v' (east p)))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    _ = (∑ p ∈ W, ((φ (east p) - φ p) - (φ (east (north p)) - φ (north p)))) -
        (∑ p ∈ W, ((φ (north p) - φ p) - (φ (north (east p)) - φ (east p)))) :=
      congrArg₂ (· - ·) (edge_flux_congr W northShift _ _ horizontal)
        (edge_flux_congr W eastShift _ _ vertical)
    _ = 0 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero
      intro p _
      rw [show east (north p) = north (east p) by rfl]
      ring

end Lax610153Proofs
