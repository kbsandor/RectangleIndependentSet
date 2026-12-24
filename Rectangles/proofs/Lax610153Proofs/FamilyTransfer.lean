import Lax610153.MixedCost
import Lax610153Proofs.MakeDivision
import Lax610153Proofs.AllHits
import Lax610153Proofs.FamilyCaps
import Lax610153Proofs.ActiveProjection
import Lax610153Proofs.PanelTests
import Lax610153Proofs.MoveStrips
import Lax610153Proofs.FrozenRings
import Lax610153Proofs.JoinPairs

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

/-- The entire set of old rows can be divided with one shared
partition per panel, even if all the strips are cyclic. -/
theorem family_divide (step : GeometricStep S t d G T H J K)
    (pr : Progress q t G H J K r u) (hs : 0 < s) (h : valid r R z) :
    ∃ D : Fin m → Set (Slice s), ∀ v,
      Division (R v).rings (change G J r.R u.R) (D v) ∧
        (D v).ncard ≤ divisions r z (links G).ncard := by
  obtain ⟨I,test⟩ := panel_tests step.transfer pr.bounded
  have one (v : Fin m) : ∃ D, Division (R v).rings (change G J r.R u.R) D ∧
      D.ncard ≤ divisions r z (links G).ncard := by
    have ready := h.1 v
    have cap := (family_caps hs h v).2.1
    obtain ⟨D,div,size⟩ :=
      division_exists r _ ready.cycles step.transfer pr.bounded pr.projection test
    have count := all_hits r _ ready.cycles cap test
    refine ⟨D,div,size.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (count.trans ?_))
      ready.count)⟩
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ready.count) _
  choose D result using one
  exact ⟨D,result⟩

/-- Only the active relations enter the subsequent omission tests.
Their tilings may temporarily contain isolated rows over saved cycles. -/
theorem transferred_paths (step : GeometricStep S t d G T H J K)
    (pr : Progress q t G H J K r u) (hs : 0 < s) (h : valid r R z)
    (v : Fin m) (div : Division (R v).rings (change G J r.R u.R) D)
    (count : D.ncard ≤ divisions r z (links G).ncard) :
    let F := change G J r.R u.R
    let P := moved F (active (R v) F D)
    short P ((base s)^m) ∧
    ∃ W, Tiling (states u) P W ∧ (locations W).ncard ≤ pathRows r u z (links G).ncard := by
  intro F P
  have ready := h.1 v
  obtain ⟨length,cap,_⟩ := family_caps hs h v
  have shortP : short P ((base s)^m) := by
    intro n a go
    by_cases pos : 0 < n
    · obtain ⟨x,_,cert⟩ := active_lift ready div pr.bounded.transfer pr.bounded.positions
        pr.projection _ _ _ pos (follows_journey go)
      exact (length _ _ cert).le
    · omega
  obtain ⟨pair,sub⟩ := active_pair ready div
  have inc (x y : Tick) (e : P x y) : u.P x y := by
    obtain ⟨a,b,ax,by',ab⟩ := e
    rw [pr.common]
    exact Or.inl ⟨a,b,ax,by',sub _ _ ab⟩
  have cost := cost_from_domain r pair sub (active_cost ready div cap count)
  have movedCost := domain_from_cost (move_cost (cost_transfer step.transfer pr.bounded) cost)
  obtain ⟨W,til,_,size⟩ := tile_by_cost u (moved_matching pr.bounded.transfer pair)
    inc movedCost shortP
  exact ⟨shortP,W,til,size⟩

end Lax610153Proofs
