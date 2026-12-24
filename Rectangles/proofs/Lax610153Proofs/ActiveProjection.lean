import Lax610153Proofs.SliceSeparation
import Lax610153Proofs.AssembleWalk
import Lax610153Proofs.NoReverseSymbol
import Lax610153Proofs.ActualTrace
import Lax610153Proofs.PartCost
import Lax610153Proofs.DomainUnion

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
variable {a b x y : Tick} {C : Cycle s} {p q : Slice s}
variable {L : Layout B} {G : Lax610153.Children.Family A L}
variable {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ} {v : Fin m}

/-- A nonempty transferred run is entirely on the old path system
or entirely on one opened slice. -/
theorem active_run (ready : Ready r M z) (div : Division M.rings F D)
    (mf : PartialMatching F) (pres : preservesPositions F)
    {t : ℕ → Tick} (pos : 0 < n) (go : follows (moved F (active M F D)) n t) :
    follows (moved F M.path) n t ∨
      ∃ p ∈ openedSet F D, follows (moved F (piece p)) n t := by
  let S : Set (Option (Slice s)) := {i | ∀ p, i = some p → p ∈ openedSet F D}
  let Q : Option (Slice s) → Lax610153.Walks.System
    | none => M.path
    | some p => piece p
  have sym : ∀ i ∈ S, ∀ x y, Q i x y → Q i y x := by
    rintro (_ | p) _
    · exact ready.paired.reverse
    · exact fun _ _ e => Or.symm e
  have apart : ∀ i ∈ S, ∀ j ∈ S, ∀ x y u v, Q i x y → Q j u v → x.1 = u.1 → i = j := by
    rintro (_ | p) hi (_ | q) hj x y u v e g eq
    · rfl
    · exact (slice_away ready div (hj q rfl).1 (edge_position g) e eq.symm).elim
    · exact (slice_away ready div (hi p rfl).1 (edge_position e) g eq).elim
    · exact congrArg some (slice_unique ready div (hi p rfl).1 (hj q rfl).1
        (edge_position e) (edge_position g) eq)
  have run : follows (moved F (fun x y => ∃ i ∈ S, Q i x y)) n t := by
    intro i hi
    obtain ⟨u,v,hu,hv,e⟩ := go i hi
    refine ⟨u,v,hu,hv,?_⟩
    rcases e with xy | ⟨p,hp,xy⟩
    · exact ⟨none,(fun p h => by cases h),xy⟩
    · exact ⟨some p,fun q h => Option.some.inj h ▸ hp,xy⟩
  obtain ⟨i,hi,walk⟩ := assemble_walk mf pres sym apart pos run
  cases i with
  | none => exact Or.inl walk
  | some p => exact Or.inr ⟨p,hi p rfl,walk⟩

/-- Projection supplies an available old walk of the same length.
A formal edge crossing an old actual gap is allowed here. -/
theorem active_lift (ready : Ready r M z) (div : Division M.rings F D)
    (mf : PartialMatching F) (pres : preservesPositions F) (proj : Projects F)
    (n : ℕ) (x y : Tick) (pos : 0 < n) (e : journey (moved F (active M F D)) n x y) :
    ∃ u, F u x ∧ certified M u n := by
  obtain ⟨t,go,rfl,_⟩ := journey_run e
  cases n with
  | zero => omega
  | succ n =>
    rcases active_run ready div mf pres pos go with path | ⟨p,hp,partRun⟩
    · obtain ⟨uv,⟨fu,_,h⟩,_⟩ := proj.walks M.path n _ _ (follows_journey path)
      obtain ⟨w,run,start,_⟩ := journey_run h
      exact ⟨uv.1,fu,w,start,Or.inl run⟩
    · obtain ⟨uv,⟨fu,_,h⟩,_⟩ := proj.walks (piece p) n _ _ (follows_journey partRun)
      obtain ⟨w,run,start,_⟩ := journey_run h
      refine ⟨uv.1,fu,w,start,Or.inr ⟨p.1,div.parent _ hp.1,
        div.opened _ hp.1 hp.2 _ _ partRun,?_⟩⟩
      exact fun i hi => edges_weaken (fun _ h => h.1) (run i hi)

theorem domain_raise {i j : ℕ} (h : domainCost P i) (le : i ≤ j) : domainCost P j := by
  obtain ⟨U,fin,size,rest⟩ := h
  exact ⟨U,fin,size.trans le,rest⟩

theorem active_cost (ready : Ready r M z) (div : Division M.rings F D)
    (cap : ∀ C ∈ M.rings, C.len ≤ k) {d : ℕ} (count : D.ncard ≤ d) :
    domainCost (active M F D) (z + d*(2*k)) := by
  have sub : openedSet F D ⊆ D := fun _ h => h.1
  have cost (p : Slice s) (hp : p ∈ openedSet F D) : domainCost (piece p) (2*k) :=
    domain_raise (part_cost (ready.cycles.regular _ (div.parent _ hp.1)) (div.whole _ hp.1))
      (Nat.mul_le_mul_left _ (cap _ (div.parent _ hp.1)))
  exact domain_or ready.cost (domain_raise
    (domain_union_le (div.finite.subset sub) piece cost)
    (Nat.mul_le_mul_right _ ((Set.ncard_le_ncard sub div.finite).trans count)))

end Lax610153Proofs
