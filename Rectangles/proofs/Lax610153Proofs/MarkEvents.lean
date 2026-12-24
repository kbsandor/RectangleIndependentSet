import Lax610153Proofs.EventFrontier
import Lax610153Proofs.GenericPanel
import Lax610153Proofs.LocalEvents
import Lax610153Proofs.StripPartition

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.TimeRanges Lax610153.Bands Lax610153.Versions
open Lax610153.StripSchedule Lax610153.WholeStrips

/-- Away from countably many coordinate lines, every interior point
of the frame is a boundary point of a prefix in the interior of its
whole strip. The statement uses the stored paths and cycles. -/
theorem mark_events {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s}
    {X : Sheet m s} (hs : 0 < s) (h : presents r X) (v : Fin m) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ p ∈ interior (boxSet B), p.1 ∉ Z → p.2 ∉ Z →
      ∃ i ∈ members X v, p ∈ interior (zone A i) ∧ ∃ t : ℝ, p ∈ frontier (portion A i t) := by
  classical
  choose! bad count read using fun i hi => local_reading (i := i) (v := v) h hi
  let E := ⋃ i ∈ members X v, bad i
  have finite := members_finite h v
  have countTimes : E.Countable := finite.countable.biUnion count
  obtain ⟨Z,countLines,panel⟩ := generic_panel r E countTimes
  refine ⟨Z,countLines,?_⟩
  intro p hp hx hy
  obtain ⟨C,hC,t,ht,_,state,parts⟩ := panel p hp hx hy
  let a : Tick := ((C,t),true)
  obtain ⟨i,⟨hi,occupied⟩,_⟩ := whole_unique h v a (state true)
  have allowed : time a ∉ bad i := fun hit => ht (Set.mem_iUnion₂.mpr ⟨i,hi,hit⟩)
  obtain ⟨z,l,u,mid,readsWhole,readsPrefix⟩ := read i hi a occupied allowed
  obtain ⟨inside,left,right⟩ := parts l u mid.1 mid.2
  have insideZone : p ∈ interior (zone A i) :=
    local_whole hC (mid.1.trans mid.2).le (fun y hy => ⟨true,readsWhole y hy⟩) inside
  have atPrefix : p ∈ frontier (portion A i z) :=
    local_frontier hC ((strip_intervals hs h hi).2 z) mid left right readsPrefix
  exact ⟨i,hi,insideZone,z,atPrefix⟩

end Lax610153Proofs
