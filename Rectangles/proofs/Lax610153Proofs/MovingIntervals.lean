import Lax610153.Returns
import Lax610153Proofs.OrbitMap
import Lax610153Proofs.OrbitLimits
import Lax610153Proofs.OrbitSide
import Lax610153Proofs.BackwardOrbit

namespace Lax610153Proofs
open Lax610153.Returns
variable {h : ℝ ≃o ℝ} {z x : ℝ} {s : ℕ}
/-- The indexed intervals cover precisely the part reachable without
crossing a fixed point. They contain the departure end in both directions. -/
theorem moving_intervals (h : ℝ ≃o ℝ) (z : ℝ) (moves : h z ≠ z) :
    ∃ I, Orbit h z I := by
  rcases lt_or_gt_of_ne moves with neg|pos
  · obtain ⟨f,zero,step,dec,shift,apart,whole⟩ := backward_orbit h z neg
    refine ⟨fun i => Set.Ioc (f (i+1)) (f i),?_,apart,whole,fun i => by
      simpa only [add_assoc, show (1:ℤ)+1 = 2 by decide] using shift i,
      f,zero,step,Or.inr ⟨dec,fun _ => rfl⟩⟩
    exact fun i => ⟨Set.nonempty_Ioc.mpr (dec (by omega)),Set.ordConnected_Ioc⟩
  · obtain ⟨f,zero,step,inc,shift,apart⟩ := orbit_map h z pos
    refine ⟨fun i => Set.Ico (f i) (f (i+1)),?_,apart,?_,fun i => by
      simpa only [add_assoc, show (1:ℤ)+1 = 2 by decide] using shift i,
      f,zero,step,Or.inl ⟨inc,fun _ => rfl⟩⟩
    · exact fun i => ⟨Set.nonempty_Ico.mpr (inc (by omega)),Set.ordConnected_Ico⟩
    · intro x
      subst z
      exact ⟨orbit_bracket h f step inc x,
        fun ⟨i,hi⟩ => (orbit_side h f step inc x i hi).2⟩

theorem orbit_unique {I : ℤ → Set ℝ} (o : Orbit h z I) (hx : x ∈ component h z) :
    ∃! i, x ∈ I i := by
  obtain ⟨i,hi⟩ := (o.whole x).mp hx
  exact ⟨i,hi,fun j hj => by
    by_contra ne
    exact Set.disjoint_left.mp (o.apart j i ne) hj hi⟩

end Lax610153Proofs
