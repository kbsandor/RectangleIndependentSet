import Lax610153Proofs.ChosenOrientation
import Lax610153Proofs.PathUniqueness

namespace Lax610153Proofs
open Lax610153.Strips Lax610153.Paths Lax610153.Orientation Lax610153.TimeRanges
open Lax610153.Walks

/-- The chosen orientation and the uniqueness of a complete directed
path force a shared position into the same row of the same strip. -/
theorem strip_no_overlap {P : Lax610153.Walks.System} {U : Set Strip}
    (p : Paired P) (valid : ∀ u ∈ U, Path P u)
    (starts : ∀ u ∈ U, ∀ v ∈ U, ∀ x ∈ u.start, x ∈ v.start → u = v)
    {z : Tick} {u v : Strip} {i j : ℕ} (hu : u ∈ U) (hv : v ∈ U)
    (hi : i ≤ u.len) (hj : j ≤ v.len) (a : lies u i z) (b : lies v j z) :
    u = v ∧ i = j := by
  obtain ⟨x, hx, first⟩ := a
  obtain ⟨y, hy, second⟩ := b
  have pos : (u.route x i).1 = (v.route y j).1 := first.trans second.symm
  have pathU := valid u hu
  have pathV := valid v hv
  have traceU := pathU.trace x hx
  have traceV := pathV.trace y hy
  by_cases bit : (u.route x i).2 = (v.route y j).2
  · obtain ⟨index, _, same⟩ := path_unique p traceU traceV hi hj (Prod.ext pos bit)
    have equalStart := same 0 (Nat.zero_le _)
    rw [pathU.beginAt x hx, pathV.beginAt y hy] at equalStart
    exact ⟨starts u hu v hv x hx (equalStart.symm ▸ hy), index⟩
  · have flipBit : Bool.not (u.route x i).2 = (v.route y j).2 := by
      revert bit
      cases (u.route x i).2 <;> cases (v.route y j).2 <;> simp
    have index : u.len - (u.len - i) = i := by omega
    have state : flipPath u.len (u.route x) (u.len - i) = v.route y j := by
      simpa only [flipPath, index] using (Prod.ext pos flipBit : other (u.route x i) = v.route y j)
    obtain ⟨_, len, same⟩ :=
      path_unique p (reverse_complete p traceU) traceV (Nat.sub_le _ _) hj state
    have chosenV : chosen u.len (v.route y) := len.symm ▸ pathV.orient y hy
    have opposite : ∀ t ≤ u.len, sameCopy (flipPath u.len (u.route x) t) (v.route y t) := by
      intro t ht
      rw [same t ht]
      exact ⟨rfl, rfl⟩
    exact (opposite_orientation (pathU.orient x hx) opposite chosenV).elim

end Lax610153Proofs
