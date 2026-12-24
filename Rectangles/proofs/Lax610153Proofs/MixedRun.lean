import Lax610153Proofs.LinearUpdate
import Lax610153.Levels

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
variable {ι : Type} [DecidableEq ι] {S : ι → Segment} {q : State ι} {d : ℕ}
variable {R : Fin m → Layer s} {U : Systems m} {w : Tick → Fin m}
open Lax610153.MixedUpdate
open Lax610153.RowAccounting Lax610153.StripSchedule Lax610153.Levels
variable {X Y : Sheet m s}
open Lax610153.Definitions Lax610153.StripPolicy
variable {α : Type} [LinearOrder α] {g : Rules ι} {policy : Policy S B m s α}
variable {h j t : Level S B m s} {ds : List ℕ} {total : ℕ}

theorem next_sheet (hm : 0 < m) (hs : 2 ≤ s)
    (large : 1024 ≤ m) (square : s = m^2)
    (move : Advance g policy h d j) (start : presents h.book X) :
    ∃ Y, presents j.book Y ∧ followsLevel h j d X Y := by
  rcases move.result with ⟨rfl,init⟩ | ⟨N,G,H,J,K,step,pr,_⟩
  · exact ⟨X,start,Or.inl ⟨rfl,init,rfl⟩⟩
  obtain ⟨Y,next,update,cost⟩ :=
    linear_update step pr hm hs large square h.recorded move.keeps move.marks move.teeth start
  exact ⟨Y,next,Or.inr ⟨N,G,H,J,K,step,pr,update,cost⟩⟩

/-- Iterate on the common levels of any pairing schedule. The caller
does not have to supply the per-version strip systems of later levels. -/
theorem mixed_run (hm : 0 < m) (hs : 2 ≤ s)
    (large : 1024 ≤ m) (square : s = m^2)
    (run : Run g policy h ds t total) (start : presents h.book X) :
    ∃ Y, Trail g policy h X ds t Y total ∧ presents t.book Y := by
  induction run generalizing X with
  | nil => exact ⟨X,.nil start,start⟩
  | cons a _ ih =>
    obtain ⟨Y,next,step⟩ := next_sheet hm hs large square a start
    obtain ⟨Z,rest,last⟩ := ih next
    exact ⟨Z,.cons start a step rest,last⟩

end Lax610153Proofs
