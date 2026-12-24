import Lax610153.ReturnComponents

namespace Lax610153Proofs
open Lax610153.ReturnComponents

theorem finite_component_order (h : ℝ ≃o ℝ) (z : ℝ) : (component h z).OrdConnected := by
  change Set.OrdConnected (Set.ordConnectedComponent {t | h t ≠ t} z)
  infer_instance

theorem finite_component_same {h : ℝ ≃o ℝ} {x y : ℝ} (e : y ∈ component h x) :
    component h x = component h y := by
  change Set.ordConnectedComponent {t | h t ≠ t} x = Set.ordConnectedComponent {t | h t ≠ t} y
  exact Set.ordConnectedComponent_eq e

theorem finite_component_self {h : ℝ ≃o ℝ} {x : ℝ} :
    x ∈ component h x ↔ h x ≠ x := by
  change x ∈ Set.ordConnectedComponent {t | h t ≠ t} x ↔ x ∈ {t | h t ≠ t}
  exact Set.self_mem_ordConnectedComponent

theorem finite_component_next {h : ℝ ≃o ℝ} {x : ℝ} (m : h x ≠ x) : h x ∈ component h x := by
  intro y hy fixed
  have different : x ≠ y := fun eq => m (eq.symm ▸ fixed)
  have within : y ∈ Set.uIcc x (h x) := hy
  rcases Set.mem_uIcc.mp within with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · have cross := h.strictMono (lt_of_le_of_ne lo different)
    rw [fixed] at cross
    exact cross.not_ge hi
  · have cross := h.strictMono (lt_of_le_of_ne hi different.symm)
    rw [fixed] at cross
    exact cross.not_ge lo

end Lax610153Proofs
