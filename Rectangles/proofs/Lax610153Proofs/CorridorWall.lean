import Lax610153.Corridors
import Lax610153.Detours
import Mathlib.Tactic.IntervalCases

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.LinkChains
open Lax610153.Corridors Lax610153.Detours

private theorem corridor_alignment (e : Corridor) (i : ℕ) (hi : i < 7) :
    aligned (bend e i) (bend e (i+1)) := by
  interval_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem corridor_nonzero (e : Corridor) (i : ℕ) (hi : i < 7) :
    bend e i ≠ bend e (i+1) := by
  have ad := e.ab.trans (e.bc.trans e.cd)
  interval_cases i <;> simp [bend, e.ab.ne', e.cd.ne', ad.ne,
    e.uv.ne, e.uv.ne', e.vw.ne, e.vw.ne']

private theorem corridor_incidence (e : Corridor) (i j : ℕ) (ij : i < j) (hj : j < 7)
    (p : Point) (onI : p ∈ Set.uIcc (bend e i) (bend e (i+1)))
    (onJ : p ∈ Set.uIcc (bend e j) (bend e (j+1))) :
    j = i+1 ∧ p = bend e j := by
  have hi : i < 7 := ij.trans hj
  have ab := e.ab
  have bc := e.bc
  have cd := e.cd
  have ad := ab.trans (bc.trans cd)
  have uv := e.uv
  have vw := e.vw
  interval_cases i <;> interval_cases j <;>
    simp only [bend, Set.uIcc_prod_eq, Set.uIcc_self, Set.mem_prod, Set.mem_singleton_iff,
      Set.uIcc_of_ge ab.le, Set.uIcc_of_ge cd.le,
      Set.uIcc_of_le ad.le, Set.uIcc_of_le uv.le, Set.uIcc_of_ge uv.le,
      Set.uIcc_of_le vw.le, Set.uIcc_of_ge vw.le, Set.mem_Icc] at onI onJ <;>
    rcases onI with ⟨xi, yi⟩ <;> rcases onJ with ⟨xj, yj⟩
  all_goals
    first
    | exact ⟨rfl, Prod.ext (by first | assumption | linarith) (by first | assumption | linarith)⟩
    | exfalso; linarith

/-- The seven exposed sides of a corridor form a simple orthogonal chain. -/
theorem corridor_path (e : Corridor) :
    axisChain Set.univ 7 (bend e) ∧ simpleChain 7 (bend e) := by
  exact ⟨fun i hi => ⟨corridor_alignment e i hi, Set.subset_univ _⟩,
    corridor_nonzero e, corridor_incidence e⟩

/-- The corridor wall is an arc between the two roof endpoints. -/
theorem corridor_arc (e : Corridor) : arc (e.b,e.w) (e.c,e.w) 7 (wall e) := by
  refine ⟨7, le_rfl, bend e, (corridor_path e).1, (corridor_path e).2, rfl, rfl, ?_⟩
  exact Set.insert_eq_of_mem ⟨0, by decide, Set.left_mem_uIcc⟩

end Lax610153Proofs
