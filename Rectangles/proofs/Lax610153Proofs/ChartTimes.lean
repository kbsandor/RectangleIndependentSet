import Lax610153Proofs.ReturnClock

namespace Lax610153Proofs
open Lax610153.Predecessor Lax610153.Groups Lax610153.Ports Lax610153.Transfer
open Lax610153.TimeRanges Lax610153.Intervals Lax610153.Orientation Lax610153.Versions

variable {B : Cell} {A : Source B} {m s : ℕ}

/-- Reading a common interval at either end gives a nonempty interval
inside that panel's time bounds. -/
theorem arc_read_range (r : Record A m s) {e : Arc} (he : e ∈ r.D) {i : Entry}
    (hi : i = e.pos ∨ i = e.neg) :
    i.1 ∈ A.U ∧ (priorReading A i '' e.span).Nonempty ∧
      (priorReading A i '' e.span).OrdConnected ∧
      priorReading A i '' e.span ⊆ Set.Icc (r.R.lo i.1) (r.R.hi i.1) := by
  have arc := r.table.valid e he
  have entry : i ∈ entries A.U A.P := by
    rcases hi with rfl | rfl
    · exact arc.hi
    · exact arc.lo
  obtain ⟨l, u, le, span⟩ := arc.closed
  have nonempty : e.span.Nonempty := by
    rw [span]
    exact ⟨l, le_rfl, le⟩
  have connected : IsPreconnected e.span := by
    rw [span]
    exact isPreconnected_Icc
  have clock := (A.timed.schedule i.1 entry.1).clocks i.2 entry.2
  refine ⟨entry.1, nonempty.image _, (connected.image _ clock.cont.continuousOn).ordConnected, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have portMem : t ∈ port i.1 i.2 := by
    rcases hi with rfl | rfl
    · exact interior_subset (arc.sub ht).1
    · exact interior_subset (arc.sub ht).2
  have bounds := r.range.readings i entry t portMem
  exact ⟨bounds.1.le, bounds.2.le⟩

/-- An arc joins different copies. Their physical bank signs differ. -/
theorem arc_separate (r : Record A m s) (x y : Tick) (xy : r.P x y) : ¬sameCopy x y := by
  intro same
  obtain ⟨i, hi, j, hj, _, different, t, rfl, rfl⟩ := arc_sides r.table xy
  exact different (congrArg (fun z : Entry => (physical z).2) (same_index r.range hi hj same))

end Lax610153Proofs
