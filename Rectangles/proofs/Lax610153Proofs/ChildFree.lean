import Lax610153Proofs.ChildSupport
import Lax610153Proofs.ChildBanks
import Lax610153Proofs.SideFree
import Lax610153Proofs.FitCuts

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Spines Lax610153.Combs Lax610153.Regions
open Lax610153.Extensions Lax610153.Groups Lax610153.Panels Lax610153.Arms
open Lax610153.Sweeps Lax610153.Slices Lax610153.Subdivision Lax610153.Provisional

/-- Child sides avoid the retained arms, and an interior child cut meets
at most one arm assigned to that child. -/
theorem child_free {ι : Type} [DecidableEq ι] {S : ι → Segment} {q : State ι}
    {g : Rules ι} {d : ℕ} {B : Cell} {A : Source B} {N : Layout B}
    {G : Lax610153.Children.Family A N} {C : Set Cell}
    (h : Recorded S B q N.D) (hd : 0 < d) (stop : Stopped S B g d q)
    (hc : C ∈ G.U) :
    (∀ s : Segment, points s ⊆ frontier (area C) → (contacts S q.free s).card ≤ 18 * (d + 2)) ∧
      (∀ t : ℝ, CutBound S q.free d ((G.part C).m.cutAt t)) := by
  have host := G.parent C hc
  have sub := child_subset hc
  obtain ⟨finite, _, _, _, region⟩ := G.boxes C hc
  have ready := G.ready C hc
  constructor
  · intro s hs
    have closed : IsClosed (area C) :=
      finite.isClosed_biUnion fun _ _ => isClosed_Icc.prod isClosed_Icc
    have boundary : frontier (area C) ⊆ area C := by
      intro p hp
      simpa only [closed.closure_eq] using frontier_subset_closure hp
    exact side_free h hd stop host s (hs.trans (boundary.trans sub))
      (fun w hw x bx => (assigned_clear hc host hw bx).mono Set.Subset.rfl hs)
  · intro t
    let cut := (G.part C).m.cutAt t
    obtain ⟨smallCut, inside⟩ := motion_cuts ready.valid t
    rw [← region] at inside
    have struck (w : Stroke) (hw : w ∈ carried N.M N.E (G.host C))
        (x : ℝ) (bx : AtBase N.M w.tip.rod x) (hit : (arm w.tip x ∩ cut).Nonempty) :
        w ∈ (G.part C).arms ∧ t = (G.part C).m.time w := by
      have touches : (arm w.tip x ∩ interior (area C)).Nonempty := by
        obtain ⟨p, hp, hit⟩ := hit
        exact ⟨p, hp, inside hit⟩
      have assigned := assigned_inside hc host hw bx touches
      refine ⟨assigned, ?_⟩
      by_contra notTime
      have atCut := fit_cut ready.valid (ready.fits w assigned x bx) t
      rw [if_neg notTime] at atCut
      exact hit.ne_empty atCut
    refine inside_cut h hd stop host (inside.trans (interior_mono sub)) ?_ smallCut
    intro w hw x bx hit v hv y by' hit'
    obtain ⟨assignW, timeW⟩ := struck w hw x bx hit
    obtain ⟨assignV, timeV⟩ := struck v hv y by' hit'
    exact ready.distinct assignW assignV (timeW.symm.trans timeV)

end Lax610153Proofs
