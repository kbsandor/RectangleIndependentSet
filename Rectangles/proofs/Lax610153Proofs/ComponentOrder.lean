import Lax610153.Returns
import Lax610153Proofs.FiniteBlockComponentOrder

namespace Lax610153Proofs
open Lax610153.Returns

theorem component_order (h : ℝ ≃o ℝ) (z : ℝ) : (component h z).OrdConnected :=
  finite_component_order h z

theorem component_same {h : ℝ ≃o ℝ} {x y : ℝ} (e : y ∈ component h x) :
    component h x = component h y :=
  finite_component_same e

theorem component_self {h : ℝ ≃o ℝ} {x : ℝ} :
    x ∈ component h x ↔ h x ≠ x :=
  finite_component_self

theorem component_next {h : ℝ ≃o ℝ} {x : ℝ} (m : h x ≠ x) : h x ∈ component h x :=
  finite_component_next m

end Lax610153Proofs
