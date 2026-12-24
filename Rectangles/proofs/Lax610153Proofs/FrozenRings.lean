import Lax610153.CycleDivision
import Lax610153Proofs.EdgesTransport
import Lax610153Proofs.ActualTrace
import Lax610153Proofs.NoReverseSymbol

namespace Lax610153Proofs
open Lax610153.Spines Lax610153.Combs
open Lax610153.Groups Lax610153.Predecessor Lax610153.Subdivision
open Lax610153.Transfer Lax610153.TimeRanges Lax610153.Copies
open Lax610153.Walks Lax610153.Bands Lax610153.ItineraryWindows
open Lax610153.Orientation Lax610153.CyclicStrip Lax610153.CycleDivision
open Lax610153.StripFamily Lax610153.Update Lax610153.Versions

variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
variable {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
variable {ι : Type} [DecidableEq ι] {S : ι → Segment} {q t : State ι} {d m s : ℕ}

private theorem part_edges_sub {C : Cycle s} {W : Set ℝ} {a b : Tick}
    (edge : edges C (part C W) a b) : edges C C.base a b := by
  have lift {x y : Tick} (h : arc C (part C W) x y) : arc C C.base x y := by
    obtain ⟨v, hv, i, hi, w, hw, j, hj, advance, e₁, e₂⟩ := h
    exact ⟨v, hv.1, i, hi, w, hw.1, j, hj, advance, e₁, e₂⟩
  exact edge.imp lift lift

/-- The saved slices remain disjoint regular strips in the new record.
Each saved slice contributes at most one strip. -/
theorem frozen_rings {r : Record A m s} {u : Record T m s}
    {R : Set (Cycle s)} {D : Set (Slice s)}
    (step : GeometricStep S t d G T H J K) (pr : Progress q t G H J K r u)
    (rings : Rings r R) (div : Division R (change G J r.R u.R) D) :
    let F := change G J r.R u.R
    Rings u (frozen F D) ∧ (frozen F D).ncard ≤ D.ncard := by
  dsimp only
  let F := change G J r.R u.R
  have fin : {p ∈ D | saved F p}.Finite := div.finite.subset (fun _ hp => hp.1)
  have arrival {a b : Tick} (edge : F a b) : b ∈ states u := by
    obtain ⟨x, y, transfer, _, rfl⟩ := edge
    have liveTarget := (pr.bounded.linksIn x y transfer).2
    refine ⟨?_, liveTarget.2.1.le, liveTarget.2.2.le⟩
    change y.1.1 ∈ T.U
    rw [step.next.groups]
    exact liveTarget.1.1
  refine ⟨⟨fin.image _, ?_, ?_, ?_, ?_⟩,
    (Set.ncard_image_le fin).trans (Set.ncard_le_ncard (fun _ hp => hp.1) div.finite)⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hp.2.1
  · rintro _ ⟨p, hp, rfl⟩ i hi x hx
    exact arrival (hp.2.2 i hi x hx).1
  · rintro _ ⟨p, hp, rfl⟩ x y edge
    rw [edges_transport hp.2.2 pr.bounded.transfer] at edge
    obtain ⟨a, b, ha, hb, e⟩ := edge
    rw [pr.common]
    exact Or.inl ⟨a, b, ha, hb, rings.sub _ (div.parent p hp.1) a b (part_edges_sub e)⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨w, hw, rfl⟩ a ha hb
    obtain ⟨x, oldX, moveX⟩ := transport_position hp.2.2 ha
    obtain ⟨y, oldY, moveY⟩ := transport_position hw.2.2 hb
    have equal := pr.bounded.positions x a y a moveX moveY rfl
    obtain ⟨b, hb, i, hi, eqI⟩ := oldX
    obtain ⟨c, hc, j, hj, eqJ⟩ := oldY
    have parents : p.1 = w.1 :=
      rings.apart _ (div.parent p hp.1) _ (div.parent w hw.1) x
        ⟨b, hb.1, i, hi, eqI⟩ ⟨c, hc.1, j, hj, eqJ.trans equal.symm⟩
    have rowsEqual := eqI.trans (equal.trans eqJ.symm)
    rw [← parents] at rowsEqual
    have params := (rings.regular _ (div.parent p hp.1)).unique i hi j (parents.symm ▸ hj)
      b hb.1 c (parents.symm ▸ hc.1) rowsEqual
    have sameSlice := div.apart p hp.1 w hw.1 parents (time c) (params.2 ▸ hb.2) hc.2
    exact congrArg (fun p : Slice s => transport p.1 p.2 F) sameSlice

/-- A positive walk of a frozen strip transfers from a certified old ring
walk with the same length. Every departure has an old preimage. -/
theorem frozen_walk {F : Lax610153.Walks.System} {M : Layer s} {D : Set (Slice s)}
    (div : Division M.rings F D) (proj : Projects F) (mf : PartialMatching F)
    {n : ℕ} {a : ℕ → Tick} (pos : 0 < n) (go : inRing (frozen F D) n a) :
    (∀ i < n, ∃ x, F x (a i)) ∧ ∃ x, F x (a 0) ∧ certified M x n := by
  obtain ⟨_, ⟨p, hp, rfl⟩, lengthBound, run⟩ := go
  rw [edges_transport hp.2.2 mf] at run
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨x, _, moveX, _⟩ := run i hi
    exact ⟨x, moveX⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    obtain ⟨e, ⟨startTransfer, _, oldRun⟩, _⟩ :=
      proj.walks (edges p.1 (part p.1 p.2)) k (a 0) (a (k + 1)) (follows_journey run)
    obtain ⟨b, bRun, start, _⟩ := journey_run oldRun
    refine ⟨e.1, startTransfer, b, start, Or.inr ⟨p.1, div.parent p hp.1, lengthBound, ?_⟩⟩
    exact fun i hi => part_edges_sub (bRun i hi)

end Lax610153Proofs
