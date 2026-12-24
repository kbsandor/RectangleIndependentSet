import Lax610153Proofs.ComposeBands
import Lax610153Proofs.ChartJoin
import Lax610153Proofs.ForwardWindows

/-!
# A decision read on both sides of an edge is constant on a finite band split
-/

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Paths
open Lax610153.Bands Lax610153.BandMaps Lax610153.ItineraryWindows
open Lax610153.Predecessor
open Lax610153.Versions (Record)

theorem decision_bands {B : Cell} {A : Source B} {m s : ℕ} (r : Record A m s)
    {P : Lax610153.Walks.System} (p : Paired P) (sub : ∀ x y, P x y → r.P x y)
    {F G : Set (Set Tick)} (h : Charts (states r) P F) (g : Split (states r) G)
    {ok : Tick → Tick → Prop}
    (constant : ∀ x y u v, P x u → P y v → constantOn G x y →
      constantOn G (other u) (other v) → (ok x u ↔ ok y v)) :
    domainCost (fun x y => P x y ∧ ok x y) (2 * (F.ncard + G.ncard)) := by
  obtain ⟨chart, count, refineTo⟩ := chart_join h g
  obtain ⟨W, split, windowCount, win⟩ := forward_windows r p sub chart 1
  let kept := {I ∈ W | ∃ x ∈ I, ∃ y, P x y ∧ ok x y}
  have subW : kept ⊆ W := fun _ hI => hI.1
  have travel {I : Set Tick} (hI : I ∈ W) {x y : Tick} (hx : x ∈ I) (hy : y ∈ I)
      (j : ℕ) (hj : j ≤ 1) : constantOn G (route P x j) (route P y j) := by
    obtain ⟨K, hK, mapped⟩ := win.tests I hI j hj
    obtain ⟨J, hJ, incl⟩ := refineTo K hK
    exact ⟨J, hJ, incl (mapped x hx), incl (mapped y hy)⟩
  have one {x y : Tick} (edge : P x y) : route P x 1 = other y := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, route_succ, route_zero, turn, mate_match p.matching edge]
  have onKept {I : Set Tick} (hI : I ∈ kept) : I ⊆ dom (fun x y => P x y ∧ ok x y) := by
    obtain ⟨hW, y, hy, v, edge, selected⟩ := hI
    intro x hx
    have live : ¬ stop P x := by
      intro stopped
      have transfer := (window_stop chart win hW hy hx (i := 0) (by decide)).mpr stopped
      exact transfer v edge
    let u := mate P x
    have step : P x u := mate_go live
    have start : constantOn G x y := travel hW hx hy 0 (by decide)
    have finish := travel hW hx hy 1 le_rfl
    rw [one step, one edge] at finish
    exact ⟨u, step, (constant x y u v step edge start finish).mpr selected⟩
  refine ⟨kept, split.finite.subset subW, ?_, fun I hI => split.band I hI.1, ?_⟩
  · exact (Set.ncard_le_ncard subW split.finite).trans
      (windowCount.trans (Nat.mul_le_mul_left 2 count))
  · ext x
    constructor
    · rintro ⟨I, hi, hx⟩
      exact onKept hi hx
    · rintro ⟨y, edge, selected⟩
      have state := h.stays x y edge
      rw [← split.union] at state
      obtain ⟨I, hI, hx⟩ := state
      exact ⟨I, ⟨hI, x, hx, y, edge, selected⟩, hx⟩

end Lax610153Proofs
