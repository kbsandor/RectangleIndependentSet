import Lax610153Proofs.AxisLinks
import Lax610153Proofs.ReachLinks

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.LinkChains

/-- A point on a link is reachable from the start by the preceding
links and a truncation of the link that contains the point. -/
theorem reaches_trace_point {P : Region} {m : ℕ} {x : ℕ → Point}
    (chain : axisChain P m x) {z : Point} (onTrace : z ∈ trace m x) :
    reaches P m (x 0) z := by
  obtain ⟨i, hi, hz⟩ := onTrace
  let walk (j : ℕ) := if j ≤ i then x j else z
  refine ⟨i+1, Nat.succ_le_of_lt hi, walk, ?_, if_pos (Nat.zero_le _), if_neg (by omega)⟩
  intro j hj
  have before : j ≤ i := Nat.le_of_lt_succ hj
  by_cases strict : j < i
  · change aligned (walk j) (walk (j+1)) ∧ Set.uIcc (walk j) (walk (j+1)) ⊆ P
    rw [show walk j = x j from if_pos before, show walk (j+1) = x (j+1) from if_pos (by omega)]
    exact chain j (strict.trans hi)
  · have same : j = i := by omega
    subst j
    change aligned (walk i) (walk (i+1)) ∧ Set.uIcc (walk i) (walk (i+1)) ⊆ P
    rw [show walk i = x i from if_pos le_rfl, show walk (i+1) = z from if_neg (by omega)]
    have last := chain i hi
    obtain ⟨alignment, within⟩ := axis_interval last.1 Set.left_mem_uIcc hz
    exact ⟨alignment, within.trans last.2⟩

/-- Intersecting traces give a route between the two starting points. -/
theorem paths_meet {P : Region} {m n : ℕ} {x y : ℕ → Point}
    (left : axisChain P m x) (right : axisChain P n y) {z : Point}
    (hz : z ∈ trace m x) (hz' : z ∈ trace n y) :
    reaches P (m+n) (x 0) (y 0) :=
  reaches_trans (reaches_trace_point left hz) (reaches_symm (reaches_trace_point right hz'))

/-- If the first chain's endpoint lies on the second trace, the first
chain may be used whole, including when it has zero links. -/
theorem ends_meet {P : Region} {m n : ℕ} {x y : ℕ → Point}
    (left : axisChain P m x) (right : axisChain P n y) (hz : x m ∈ trace n y) :
    reaches P (m+n) (x 0) (y 0) :=
  reaches_trans ⟨m, le_rfl, x, left, rfl, rfl⟩
    (reaches_symm (reaches_trace_point right hz))

end Lax610153Proofs
