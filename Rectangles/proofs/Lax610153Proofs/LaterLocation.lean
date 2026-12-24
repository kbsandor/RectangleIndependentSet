import Lax610153Proofs.LaterTree

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.Spines Lax610153.WholeStrips Lax610153.StripSchedule Lax610153.Overlay
open Lax610153.CellGrid (component)
open Lax610153.Versions (Record)
open scoped Classical

variable {ι : Type} {B : Cell} {m s : ℕ} {A : Source B} {r : Record A m s}
variable {X : Sheet m s} {v : Fin m} {P : Region}

/-- A segment strictly inside a moved parent and a moved strip lies in
the moved interior of an original clipped tile. -/
theorem later_location (L : List (Stage ι s)) (showing : presents r X) (p : IsRegion P)
    (e : Segment) (inside : points e ⊆ interior (laterImage L P))
    {i : Index s} (hi : i ∈ members X v)
    (strip : points e ⊆ interior (laterImage L (zone A i))) :
    ∃ R ∈ clipTiles P A X v, points e ⊆ interior (laterImage L R) := by
  let Q := zone A i
  let C := closure (interior (P ∩ Q))
  let f := laterMap L
  have q : IsRegion Q :=
    (sweep_complexity r (whole_state showing hi) (whole_intervals showing hi)).1
  have c : IsRegion C := clip_region p q
  have common : points e ⊆ interior (laterImage L C) := by
    change points e ⊆ interior (laterImage L (closure (interior (P ∩ Q))))
    rw [later_clip, clip_interior (later_region L p) (later_region L q)]
    exact fun _ h => ⟨inside h, strip h⟩
  obtain ⟨y, hy⟩ := segment_nonempty e
  let x := f.symm y
  have atX : f x = y := f.apply_symm_apply y
  have orig : x ∈ interior C := by
    have mem := common hy
    rw [later_interior] at mem
    obtain ⟨z, hz, eq⟩ := mem
    have same : z = x := f.injective (eq.trans atX.symm)
    exact same ▸ hz
  have openC : interior C = interior P ∩ interior Q := clip_interior p q
  refine ⟨component C x, ⟨i, hi, x, openC ▸ orig, ?_⟩, ?_⟩
  · change component C x = closure (connectedComponentIn (interior P ∩ interior Q) x)
    rw [component, openC]
  · rw [later_component_eq, component_open_part (region_isClosed (later_region L c))]
    change points e ⊆ connectedComponentIn (interior (laterImage L C)) (f x)
    rw [atX]
    exact (segment_connected e).subset_connectedComponentIn hy common

/-- Two different original strip indices cannot both contain a nonempty
segment in their moved interiors. -/
theorem later_strip_index (L : List (Stage ι s)) (showing : presents r X)
    {i j : Index s} (hi : i ∈ members X v) (hj : j ∈ members X v) (e : Segment)
    (left : points e ⊆ interior (laterImage L (zone A i)))
    (right : points e ⊆ interior (laterImage L (zone A j))) : i = j := by
  by_contra different
  obtain ⟨y, hy⟩ := segment_nonempty e
  have apart := later_apart L ((whole_partition showing v).2 hi hj different)
  exact Set.disjoint_left.mp apart (left hy) (right hy)

end Lax610153Proofs
