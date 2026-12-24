import Lax610153Proofs.MixedRun
import Lax610153Proofs.TrailCost
import Lax610153Proofs.MatePolicy
import Lax610153Proofs.AcrossLevels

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

/-- One version for the entire sequence of positive thresholds.
The policy controls the background common records. The omission
choices of the actual strips are constructed by the updates in Trail. -/
theorem mixed_schedule {V : Finset ι} (size : proper B) (input : Free S V B)
    (hm : 0 < m) (hs : 2 ≤ s) (large : 1024 ≤ m) (square : s = m^2)
    (g : Rules ι) (ds : List ℕ) (hd : ∀ d ∈ ds, 0 < d) :
    let k := (base s)^m
    ∃ (first last : Level S B m s) (X Y : Sheet m s) (total : ℕ),
      first.q = ⟨V,∅⟩ ∧ Initial first.A first.book ∧ Q first.book X = 1+m ∧
      (∀ v, (X.layers v).rings = ∅ ∧ (locations (X.paths v)).ncard = 1) ∧
      Trail g (MateRound.neutralPolicy) first X ds last Y total ∧
      presents last.book Y ∧ last.q.free ⊆ V ∧
      Q last.book Y ≤ (fullFactor m s k)^ds.length * (1+m+total) ∧
      ∃ v : Fin m, (s*m)*missingPairs last.book Y.layers v ≤
        (4*s)*(V.card - last.q.free.card) + (s*m*64)*total := by
  intro k
  have pos : 0 < s := by omega
  obtain ⟨first,start,init⟩ := MateRound.initial_neutral_level size input m pos
  obtain ⟨last,total,run⟩ := MateRound.all_neutral_levels hm pos g first ds hd
  have sub := (charge_levels run).1
  rw [start] at sub
  obtain ⟨X,empty,price,rows⟩ := first_sheet init pos
  obtain ⟨Y,trail,done⟩ := mixed_run hm hs large square run empty
  have cost := (trail_cost trail).2.2
  have best := trail_best hm init trail
  rw [price] at cost
  rw [start] at best
  exact ⟨first,last,X,Y,total,start,init,price,rows,trail,done,sub,cost,best⟩

end Lax610153Proofs
