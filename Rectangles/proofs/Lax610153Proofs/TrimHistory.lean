import Lax610153Proofs.SkipThresholds

/-!
# Dropping the empty initial stops of a selected history
-/

namespace Lax610153Proofs

open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Extensions
open Lax610153.Rotate Lax610153.Predecessor Lax610153.Versions Lax610153.Levels
open Lax610153.StripSchedule

variable {ι α : Type} [DecidableEq ι] [LinearOrder α]
variable {S : ι → Segment} {B : Cell} {g : Rules ι} {m s : ℕ}
variable {policy : Policy S B m s α}

omit [DecidableEq ι] in
private theorem empty_geometry_rods (G : FixedGeometry S B) (empty : G.marks = ∅) :
    G.rods = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨j, hj, _⟩ := G.spines.tooth i hi
  exact (empty ▸ hj).elim

/-- A transition to zero marked spines cannot have consumed a free index.
Its fixed drawing, labels, and state coincide with the incoming geometry. -/
theorem fixed_advance_empty {first last : FixedGeometry S B} {d : ℕ}
    (move : FixedAdvance g first last d) (empty : last.marks.ncard = 0) : last = first := by
  have noMarks : last.marks = ∅ :=
    (Set.ncard_eq_zero (last.recorded.diagram.finite.subset last.spines.sub)).mp empty
  have oldMarks : first.marks = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (noMarks ▸ move.marks hi).elim
  have noRods := empty_geometry_rods last noMarks
  have oldRods := empty_geometry_rods first oldMarks
  have none : S '' ((first.q.free : Set ι) \ (last.q.free : Set ι)) = ∅ := by
    simpa [noRods, oldRods] using move.teeth.symm
  have keepFree : first.q.free ⊆ last.q.free := by
    intro i hi
    by_contra exclude
    have hit : S i ∈ S '' ((first.q.free : Set ι) \ (last.q.free : Set ι)) :=
      Set.mem_image_of_mem _ ⟨hi, exclude⟩
    exact (none ▸ hit).elim
  have free : last.q.free = first.q.free := Finset.Subset.antisymm move.free keepFree
  have comb1 : first.q.combs = ∅ := by simpa [oldRods, drawing] using first.recorded.exactUnion.symm
  have comb2 : last.q.combs = ∅ := by simpa [noRods, drawing] using last.recorded.exactUnion.symm
  have eq : last.q = first.q := congrArg₂ State.mk free (comb2.trans comb1.symm)
  have eqRods := noRods.trans oldRods.symm
  have eqMarks := noMarks.trans oldMarks.symm
  cases first
  cases last
  cases eq
  cases eqRods
  cases eqMarks
  rfl

/-- Test whether a selected visit still has zero marked spines. -/
noncomputable def zeroSpineStop (p : ℕ × FixedGeometry S B) : Bool := p.2.marks.ncard == 0

/-- Remove precisely the leading empty stops. -/
noncomputable def trimStops (stops : List (ℕ × FixedGeometry S B)) : List (ℕ × FixedGeometry S B) :=
  stops.dropWhile zeroSpineStop

/-- An omitted empty visit certifies that the initial state is stopped
at that visit's threshold. -/
theorem fixed_schedule_removed_stopped {first : FixedGeometry S B}
    {stops : List (ℕ × FixedGeometry S B)} (schedule : FixedSchedule g first stops)
    {p : ℕ × FixedGeometry S B} (removed : p ∈ stops.takeWhile zeroSpineStop) :
    p.2 = first ∧ Stopped S B g p.1 first.q := by
  induction schedule with
  | nil => simp at removed
  | @cons first next d rest _ move tail ih =>
    by_cases empty : next.marks.ncard = 0
    · have eq := fixed_advance_empty move empty
      rw [List.takeWhile_cons_of_pos (by simp [zeroSpineStop, empty])] at removed
      rcases List.mem_cons.mp removed with rfl | member
      · exact ⟨eq, eq ▸ move.stop⟩
      · exact eq ▸ ih member
    · have no : ¬zeroSpineStop (d, next) := by simpa [zeroSpineStop]
      rw [List.takeWhile_cons_of_neg no] at removed
      exact (List.not_mem_nil removed).elim

/-- The skipped prefix is geometrically unchanged, so the remaining
schedule still starts from the original recorded drawing. -/
theorem trim_fixed_schedule {first : FixedGeometry S B}
    {stops : List (ℕ × FixedGeometry S B)} (schedule : FixedSchedule g first stops) :
    FixedSchedule g first (trimStops stops) := by
  induction schedule with
  | nil => exact .nil
  | @cons first next d rest positive move tail ih =>
    by_cases empty : next.marks.ncard = 0
    · have eq := fixed_advance_empty move empty
      simpa [trimStops, zeroSpineStop, empty] using eq ▸ ih
    · simpa [trimStops, zeroSpineStop, empty] using FixedSchedule.cons positive move tail

omit [DecidableEq ι] in
/-- If the trimmed list is nonempty, its first retained visit has a spine. -/
theorem trim_stops_head_positive {stops : List (ℕ × FixedGeometry S B)}
    {p : ℕ × FixedGeometry S B} (head : (trimStops stops).head? = some p) :
    0 < p.2.marks.ncard := by
  have no := List.head?_dropWhile_not zeroSpineStop stops
  change (stops.dropWhile zeroSpineStop).head? = some p at head
  rw [head] at no
  simpa [zeroSpineStop, Nat.pos_iff_ne_zero] using no

omit [DecidableEq ι] in
/-- Removing zero-spine stops preserves the weighted list charge exactly. -/
theorem trim_stops_charge (stops : List (ℕ × FixedGeometry S B)) :
    ((trimStops stops).map (fun p => p.1 * p.2.marks.ncard)).sum =
      (stops.map (fun p => p.1 * p.2.marks.ncard)).sum := by
  induction stops with
  | nil => rfl
  | cons p stops ih =>
    by_cases empty : p.2.marks.ncard = 0
    · simpa [trimStops, zeroSpineStop, empty] using ih
    · simp [trimStops, zeroSpineStop, empty]

/-- A threshold strictly larger than the available free count is stopped.
This supplies the initial stopping condition above the full dyadic range. -/
theorem stopped_above_free_count {q : State ι} {d : ℕ} (above : q.free.card < d) :
    Stopped S B g d q := by
  intro next step
  have used := step_decreases step
  omega

end Lax610153Proofs
