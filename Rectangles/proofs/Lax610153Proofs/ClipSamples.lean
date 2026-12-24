import Lax610153.Slabs
import Lax610153Proofs.ClipSegment
import Lax610153Proofs.ComponentPieces
import Lax610153Proofs.RegularClip
import Lax610153Proofs.StripPartition

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.Spines Lax610153.WholeStrips Lax610153.StripSchedule Lax610153.Slabs
open Lax610153.Versions (Record)
open scoped Classical

/-- An open clipped component with no segment of contact with the clipping
frontier is already a whole open component of the original region. -/
theorem clip_without_rim {P Q : Region} {x : Point} (p : IsRegion P) (q : IsRegion Q)
    (hx : x ∈ interior P ∩ interior Q)
    (none : ∀ e : Segment, ¬ points e ⊆
      frontier P ∩ closure (connectedComponentIn (interior P ∩ interior Q) x)) :
    connectedComponentIn (interior P ∩ interior Q) x =
      connectedComponentIn (interior Q) x := by
  have reg : IsRegion (closure (connectedComponentIn (interior P ∩ interior Q) x)) := by
    simpa only [Lax610153.CellGrid.component, clip_interior p q] using
      component_region (clip_region p q) x
  rcases clip_contact_segment hx (region_isClosed p) reg with eq | ⟨e, hit⟩
  · exact eq
  · exact (none e (fun _ hy => ⟨(hit hy).1.1, (hit hy).2⟩)).elim

variable {B : Cell} {m s : ℕ} {A : Source B} {r : Record A m s}
variable {X : Sheet m s} {v : Fin m} {M : Finset Point}

/-- These are the indexed closed pieces of the clipped strip interiors whose
contact with the clipping frontier contains no segment. -/
def rimFreeClips (P : Region) (A : Source B) (X : Sheet m s) (v : Fin m) :
    Set (Index s × Region) :=
  {q | q.1 ∈ members X v ∧
    (∃ x ∈ interior P ∩ interior (zone A q.1),
      closure (connectedComponentIn (interior P ∩ interior (zone A q.1)) x) = q.2) ∧
    ∀ e : Segment, ¬ points e ⊆ frontier P ∩ q.2}

/-- The sample of the whole component lies in the open clipped component. -/
theorem clip_sample {P : Region} {i : Index s} {x : Point}
    (p : IsRegion P) (q : IsRegion (zone A i)) (h : samples A X v M)
    (hi : i ∈ members X v) (hx : x ∈ interior P ∩ interior (zone A i))
    (none : ∀ e : Segment, ¬ points e ⊆
      frontier P ∩ closure (connectedComponentIn (interior P ∩ interior (zone A i)) x)) :
    ∃! z, z ∈ M ∧ z ∈ connectedComponentIn (interior P ∩ interior (zone A i)) x := by
  rw [clip_without_rim p q hx none]
  exact h.2 i hi x hx.2

/-- Charging each rim-free clipped piece to its sample counts distinct
indexed pieces, even across different strips. -/
theorem clip_samples_count {P : Region} (p : IsRegion P) (showing : presents r X)
    (h : samples A X v M) :
    (rimFreeClips P A X v).Finite ∧
      (rimFreeClips P A X v).ncard ≤ (M.filter (· ∈ interior P)).card := by
  let U := rimFreeClips P A X v
  let V := M.filter (· ∈ interior P)
  have hit : ∀ a ∈ U, ∃ z ∈ V, ∃ x,
      closure (connectedComponentIn (interior P ∩ interior (zone A a.1)) x) = a.2 ∧
        z ∈ connectedComponentIn (interior P ∩ interior (zone A a.1)) x := by
    intro a ha
    obtain ⟨hi, ⟨x, hx, eq⟩, none⟩ := ha
    have reg := (sweep_complexity r (whole_state showing hi) (whole_intervals showing hi)).1
    have noSeg : ∀ e : Segment, ¬ points e ⊆
        frontier P ∩ closure (connectedComponentIn (interior P ∩ interior (zone A a.1)) x) := by
      rw [eq]
      exact none
    obtain ⟨z, hz, _⟩ := clip_sample p reg h hi hx noSeg
    exact ⟨z, Finset.mem_filter.mpr
      ⟨hz.1, (connectedComponentIn_subset _ _ hz.2).1⟩, x, eq, hz.2⟩
  choose! f hmem hroot using hit
  have maps : Set.MapsTo f U (V : Set Point) := hmem
  have inj : Set.InjOn f U := by
    rintro ⟨i,T⟩ ha ⟨j,R⟩ hb eq
    obtain ⟨x, hT, hx⟩ := hroot (i,T) ha
    obtain ⟨y, hR, hy⟩ := hroot (j,R) hb
    rw [← eq] at hy
    have same : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp ((whole_partition showing v).2 ha.1 hb.1 ne)
        (connectedComponentIn_subset _ _ hx).2 (connectedComponentIn_subset _ _ hy).2
    subst j
    refine Prod.ext rfl ?_
    rw [← hT, ← hR]
    exact congrArg closure ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)
  have fin : (V : Set Point).Finite := V.finite_toSet
  refine ⟨(fin.subset maps.image_subset).of_finite_image inj, ?_⟩
  simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard_of_injOn f maps inj fin

end Lax610153Proofs
