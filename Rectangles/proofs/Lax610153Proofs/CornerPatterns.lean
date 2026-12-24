import Lax610153.BoundaryRays
import Lax610153Proofs.ComponentReflex

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.BoundaryRays

/-- A corner has an incident boundary ray on each axis. -/
theorem corner_changes {C : Region} {z : Point × Bool}
    (corner : z ∈ corners C) (v : Bool) : ∃ s, changes C z.1 v s := by
  by_contra none
  have same (s : Bool) : side C z.1 v s true ↔ side C z.1 v s false := by
    by_contra difference
    exact none ⟨s, difference⟩
  have first := same true
  have second := same false
  simp only [corners, Set.mem_ofPred_eq] at corner
  cases v <;> simp [side] at first second <;> tauto

/-- A tagged corner survives when each of its incident boundary rays
remains a boundary ray in the containing region. -/
theorem corner_inherit {C P : Region} {z : Point × Bool}
    (corner : z ∈ corners C) (sub : C ⊆ P)
    (all : ∀ v s, changes C z.1 v s → changes P z.1 v s) : z ∈ corners P := by
  have tt := quadrant_sub (p := z.1) (r := true) (u := true) sub
  have tf := quadrant_sub (p := z.1) (r := true) (u := false) sub
  have ft := quadrant_sub (p := z.1) (r := false) (u := true) sub
  have ff := quadrant_sub (p := z.1) (r := false) (u := false) sub
  have vt := all true true
  have vf := all true false
  have ht := all false true
  have hf := all false false
  simp [changes, side] at vt vf ht hf
  clear all sub
  simp only [corners, Set.mem_ofPred_eq] at corner ⊢
  by_cases pTT : quadrant P z.1 true true <;>
    by_cases pTF : quadrant P z.1 true false <;>
    by_cases pFT : quadrant P z.1 false true <;>
    by_cases pFF : quadrant P z.1 false false <;>
    simp_all

/-- If both directions along one axis have an occupied side in the
containing region, retaining the transverse boundary rays suffices. -/
theorem corner_straight {C P : Region} {z : Point × Bool}
    (corner : z ∈ corners C) (sub : C ⊆ P) (v : Bool)
    (line : ∀ s, side P z.1 v s true ∨ side P z.1 v s false)
    (other : ∀ s, changes C z.1 (!v) s → changes P z.1 (!v) s) :
    z ∈ corners P := by
  have tt := quadrant_sub (p := z.1) (r := true) (u := true) sub
  have tf := quadrant_sub (p := z.1) (r := true) (u := false) sub
  have ft := quadrant_sub (p := z.1) (r := false) (u := true) sub
  have ff := quadrant_sub (p := z.1) (r := false) (u := false) sub
  have lineT := line true
  have lineF := line false
  have otherT := other true
  have otherF := other false
  clear line other sub
  simp only [corners, Set.mem_ofPred_eq] at corner ⊢
  cases v <;> simp [changes, side] at lineT lineF otherT otherF <;>
    by_cases pTT : quadrant P z.1 true true <;>
    by_cases pTF : quadrant P z.1 true false <;>
    by_cases pFT : quadrant P z.1 false true <;>
    by_cases pFF : quadrant P z.1 false false <;>
    simp_all <;> tauto

end Lax610153Proofs
