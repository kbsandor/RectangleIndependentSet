import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Separation.Basic

namespace Lax610153Proofs

private theorem interval_dense {a b : ℝ} (hab : a < b) {X : Set ℝ}
    (hx : X.Finite) : Set.Icc a b ⊆ closure (Set.Ioo a b \ X) := by
  have denseCompl : Dense (Xᶜ) := by
    simpa [Set.sdiff_eq] using (dense_univ.sdiff_finite hx)
  have hopen : Set.Ioo a b ⊆ closure (Set.Ioo a b \ X) :=
    denseCompl.open_subset_closure_inter isOpen_Ioo
  rw [← closure_Ioo hab.ne]
  exact closure_minimal hopen isClosed_closure

/-- Removing finitely many horizontal and vertical coordinates leaves a dense subset of the frame. -/
theorem frame_dense {a b c d : ℝ} (hab : a < b) (hcd : c < d) {X Y : Set ℝ}
    (hx : X.Finite) (hy : Y.Finite) :
    Set.Icc a b ×ˢ Set.Icc c d ⊆ closure ((Set.Ioo a b \ X) ×ˢ (Set.Ioo c d \ Y)) := by
  rw [closure_prod_eq]
  exact Set.prod_mono (interval_dense hab hx) (interval_dense hcd hy)

end Lax610153Proofs
