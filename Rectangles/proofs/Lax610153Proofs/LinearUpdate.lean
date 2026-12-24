import Lax610153Proofs.FirstStrip
import Lax610153.StripSchedule
import Lax610153Proofs.MateUpdate
import Lax610153Proofs.MateContract
import Lax610153Proofs.RenderSize
import Lax610153Proofs.LevelFactor
import Lax610153Proofs.CertifiedPaths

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

/-- The linear update, charged to all rows of the supplied tiling.
Both the interval budget and the omission rule are reconstructed. -/
theorem linear_update (step : GeometricStep S t d G T H J K)
    (pr : Progress q t G H J K r u) (hm : 0 < m) (hs : 2 ≤ s)
    (large : 1024 ≤ m) (square : s = m^2)
    (prev : Recorded S B q A.D) (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M)
    (teeth : Rod.bar '' (T.D \ T.M) =
      Rod.bar '' (A.D \ A.M) ∪ S '' ((q.free : Set ι) \ (t.free : Set ι)))
    (old : presents r X) :
    ∃ Y, presents u Y ∧
      Updated q t r u (change G J r.R u.R) (fresh G H K u.R) X.layers Y.layers
        (nextSize r u (2*totalRows X.layers X.paths) (links G).ncard (meetings G H).ncard) ∧
      Q u Y ≤ fullFactor m s ((base s)^m) * (Q r X + T.M.ncard) := by
  have pos : 0 < s := by omega
  obtain ⟨N,result⟩ := MateRound.mate_update step pr hm hs prev keep marks teeth old.1
    (MateRound.can_contract u large square)
  obtain ⟨V,til,cost⟩ := render_size pos result.output
  refine ⟨⟨N,V⟩,⟨reset_cost pos result.output til,til⟩,result,cost.trans ?_⟩
  have estimate := (level_factor m s).2 step pr (2*totalRows X.layers X.paths)
  unfold fullFactor
  rw [Nat.mul_assoc, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply estimate.trans
  apply Nat.mul_le_mul_left
  unfold Q Lax610153.RowAccounting.size
  omega

theorem first_sheet (init : Initial A r) (hs : 0 < s) :
    ∃ X, presents r X ∧ Q r X = 1 + m ∧
      ∀ v, (X.layers v).rings = ∅ ∧ (locations (X.paths v)).ncard = 1 := by
  choose V tiled count using first_strip init
  have til : Lax610153.StripBounds.stored r V := ⟨empty_paths init,tiled⟩
  let M : Fin m → Layer s := fun _ => ⟨fun _ _ => False, ∅⟩
  have h : valid r M 0 := family_start init hs
  have view : rendered r M V := by
    intro v
    have eq : r.U v = (M v).path := by
      funext x y
      exact propext ⟨fun e => (init.idle v x y e).elim,fun e => False.elim e⟩
    have all : {x ∈ states r | ¬onRing (M v).rings x} = states r := by
      simp [M,onRing]
    rw [all,← eq]
    exact til.2 v
  refine ⟨⟨M,V⟩,⟨reset_cost hs h view,view⟩,?_,fun v => ⟨rfl,count v⟩⟩
  change previousSize A + r.D.ncard + totalRows M V = _
  simp [init.cost,init.common,totalRows,slots,M,count]

end Lax610153Proofs
