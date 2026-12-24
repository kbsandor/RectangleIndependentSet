import Lax610153Proofs.SweepCover
import Lax610153Proofs.PartFrontier

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.TimeRanges Lax610153.Bands Lax610153.BandRegions Lax610153.StripPrefixes
open Lax610153.Slices

private theorem slice_in_sweep {B : Cell} {A : Source B} {C : Set Cell} (hc : C ∈ A.U)
    {f : Tick → Prop} {l u : ℝ} (lu : l ≤ u)
    (read : ∀ z ∈ Set.Ioo l u, ∃ d, f ((C,z),d)) :
    ((A.m C).part l u).region ⊆ sweep A f :=
  fun _ hp => ⟨C,hc,l,u,lu,read,hp⟩

/-- A whole open time interval that is read by a sweep contributes the
interior of its corresponding closed geometric slice. -/
theorem local_whole {B : Cell} {A : Source B} {C : Set Cell} {g : Tick → Prop}
    (hc : C ∈ A.U) {l u : ℝ} (lu : l ≤ u)
    (read : ∀ z ∈ Set.Ioo l u, ∃ d, g ((C,z),d)) {p : Point}
    (inside : p ∈ interior ((A.m C).part l u).region) :
    p ∈ interior (sweep A g) :=
  interior_mono (slice_in_sweep hc lu read) inside

private theorem local_frontier_of_sides {B : Cell} {A : Source B} {C : Set Cell}
    {f : Tick → Prop} {n : ℕ} (hc : C ∈ A.U) (rep : intervals f n)
    {a b c d : ℝ} (ab : a ≤ b) (cd : c ≤ d) {p : Point}
    (entered : p ∈ frontier ((A.m C).part a b).region)
    (omitted : p ∈ frontier ((A.m C).part c d).region)
    (read : ∀ z ∈ Set.Ioo a b, f ((C,z),true))
    (unread : ∀ z ∈ Set.Ioo c d, ¬ f ((C,z),true)) :
    p ∈ frontier (sweep A f) := by
  have closed {l u : ℝ} (lu : l ≤ u) : IsClosed ((A.m C).part l u).region :=
    motion_region_closed (part_valid (A.valid C hc) lu).1
  have memEntered : p ∈ ((A.m C).part a b).region := (closed ab).closure_eq ▸ entered.1
  have memOmitted : p ∈ ((A.m C).part c d).region := (closed cd).closure_eq ▸ omitted.1
  let g (x : Tick) := x.1.1 = C ∧ x.1.2 ∈ Set.Ioo c d
  have apart : Disjoint (interior (sweep A f)) (sweep A g) := by
    apply sweep_apart_projected A
    rintro D _ z ⟨e,he⟩ ⟨_,same,hz⟩
    change D = C at same
    subst D
    have copy : (((C,z),e) : Tick).1 = (((C,z),true) : Tick).1 := rfl
    exact unread z hz ((interval_copy_independent rep copy).mp he)
  have inEntered : p ∈ sweep A f :=
    slice_in_sweep hc ab (fun z hz => ⟨true,read z hz⟩) memEntered
  have inOmitted : p ∈ sweep A g :=
    slice_in_sweep hc cd (fun _ hz => ⟨true,rfl,hz⟩) memOmitted
  exact ⟨subset_closure inEntered,fun inside => Set.disjoint_left.mp apart inside inOmitted⟩

/-- A point on the common slice frontier is on the full strip prefix
frontier when the prefix reads exactly one side of the local interval.
The copy of the threshold point does not affect this conclusion. -/
theorem local_frontier {B : Cell} {A : Source B} {C : Set Cell} {f : Tick → Prop} {n : ℕ}
    (hc : C ∈ A.U) (rep : intervals f n) {l t u : ℝ} (mid : t ∈ Set.Ioo l u) {p : Point}
    (first : p ∈ frontier ((A.m C).part l t).region)
    (last : p ∈ frontier ((A.m C).part t u).region)
    (read : (∀ z ∈ Set.Ioo l u, f ((C,z),true) ↔ z ≤ t) ∨
      (∀ z ∈ Set.Ioo l u, f ((C,z),true) ↔ t ≤ z)) :
    p ∈ frontier (sweep A f) := by
  rcases read with left | right
  · apply local_frontier_of_sides hc rep mid.1.le mid.2.le first last
    · exact fun z hz => (left z ⟨hz.1,hz.2.trans mid.2⟩).mpr hz.2.le
    · exact fun z hz hit => hz.1.not_ge ((left z ⟨mid.1.trans hz.1,hz.2⟩).mp hit)
  · apply local_frontier_of_sides hc rep mid.2.le mid.1.le last first
    · exact fun z hz => (right z ⟨mid.1.trans hz.1,hz.2⟩).mpr hz.1.le
    · exact fun z hz hit => hz.2.not_ge ((right z ⟨hz.1,hz.2.trans mid.2⟩).mp hit)

end Lax610153Proofs
