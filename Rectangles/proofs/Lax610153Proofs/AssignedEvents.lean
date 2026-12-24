import Lax610153Proofs.PathReading
import Lax610153Proofs.PathPrefixRows
import Lax610153Proofs.PrefixRows
import Lax610153Proofs.CycleEvents
import Lax610153Proofs.SliceSeparation
import Lax610153Proofs.FamilyCaps

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Groups
open Lax610153.Predecessor Lax610153.Bands Lax610153.BandMaps Lax610153.ItineraryWindows
open Lax610153.Versions (Record base)
open Lax610153.CyclicStrip Lax610153.Availability Lax610153.ReturnBands Lax610153.Returns
open Lax610153.CycleRows Lax610153.PhaseCharts Lax610153.Traversals
open scoped Classical
variable {B : Cell} {A : Source B} {m s : ℕ}
open Lax610153.CycleDivision Lax610153.StripFamily Lax610153.Paths Lax610153.Copies
open Lax610153.Spines Lax610153.Combs Lax610153.Subdivision Lax610153.Refinement
open Lax610153.Transfer Lax610153.Update Lax610153.Versions Lax610153.StripBounds
open Lax610153.Strips Lax610153.WindowTests Lax610153.CycleOutput Lax610153.CycleCosts
open Lax610153.LocalStrips Lax610153.Deletions Lax610153.ReturnTests Lax610153.Required
variable {T : Source B} {r : Record A m s} {u : Record T m s} {M : Layer s}
variable {F E P : Lax610153.Walks.System} {D : Set (Slice s)} {z k n : ℕ}
variable {a b x y : Tick} {C : Cycle s} {p : Slice s}
variable {L : Layout B} {G : Lax610153.Children.Family A L}
variable {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ} {v : Fin m}
open Lax610153.MixedCost Lax610153.Extensions
variable {ι : Type} [DecidableEq ι] {S : ι → Segment} {q t : State ι} {d : ℕ}
variable {R : Fin m → Layer s} {U : Systems m} {w : Tick → Fin m}
open Lax610153.MixedUpdate
open Lax610153.RowAccounting Lax610153.StripSchedule Lax610153.Levels
variable {X Y : Sheet m s}
open Lax610153.PrefixOrder Lax610153.StripPrefixes Lax610153.Sweeps

theorem one_event (present : presents r X) (v : Fin m)
    (e : protectedPairs (X.layers v) a b) : oneEvent X v a b := by
  rcases e with path | ⟨C,hC,g⟩
  · exact Or.inl (path_together present v path)
  have reg := (present.1.1 v).cycles.regular _ hC
  refine Or.inr ⟨C,hC,?_,cycle_event reg g⟩
  obtain ⟨_,_,edge⟩ := g
  obtain ⟨x,hx,i,hi,eq⟩ := edge_position edge
  exact ⟨time x,x,⟨hx.1,upto_refl reg _⟩,i,hi,eq⟩

/-- The actual two arm events witnessing representation enter at the
same threshold in a single strip. This statement is in panel times. -/
theorem assigned_event (present : presents r X) (v : Fin m) {j : Rod}
    (h : represented A r.R (protectedPairs (X.layers v)) j) :
    ∃ i ∈ A.M, i.label = j.label ∧ ∃ C ∈ A.U, ∃ D ∈ A.U,
      ∃ w ∈ carried A.M A.E C, ∃ u ∈ carried A.M A.E D,
        w.tip = ⟨j,true⟩ ∧ u.tip = ⟨j,false⟩ ∧
          oneEvent X v (eventCopy A r.R C i w) (eventCopy A r.R D i u) := by
  obtain ⟨i,hi,label,C,hC,D,hD,w,hw,u,hu,tw,tu,edge⟩ := h
  exact ⟨i,hi,label,C,hC,D,hD,w,hw,u,hu,tw,tu,one_event present v edge⟩

/-- Counts all prefix bands, including singleton bands and empty
prefixes. The clocks have no bound on their number of linear pieces. -/
theorem strip_prefixes (hs : 0 < s) (present : presents r X) (v : Fin m) :
    let k := (base s)^m
    (∀ u ∈ X.paths v, u.len + 1 ≤ k ∧ ∀ z, intervals (pathReading u z) (u.len + 1)) ∧
    (∀ C ∈ (X.layers v).rings, C.len ≤ k ∧ ∀ z, intervals (reading C z) ((s+1)*C.len)) := by
  intro k
  obtain ⟨length,cap,_⟩ := family_caps hs present.1 v
  refine ⟨?_,fun C hC => ⟨cap _ hC,prefix_rows ((present.1.1 v).cycles.regular C hC)⟩⟩
  intro u hu
  have path := (present.2 v).valid u hu
  obtain ⟨_,x,hx,_⟩ := (path.interval 0 (Nat.zero_le _)).nonempty
  exact ⟨length _ _ ⟨u.route x,rfl,Or.inl (path.trace x hx).1⟩,path_prefix_rows path⟩

end Lax610153Proofs
