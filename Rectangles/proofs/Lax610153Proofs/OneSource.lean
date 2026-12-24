import Lax610153.Children
import Lax610153Proofs.Reclock

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Shapes Lax610153.ChainShapes
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs
open Lax610153.Sweeps Lax610153.Schedules Lax610153.Transfer
open Lax610153.Pieces
open Lax610153.Copies Lax610153.Provisional
open Lax610153.Transport
open Lax610153.Slices
open Lax610153.Subdivision Lax610153.Children

variable {B R : Cell} {A : Source B} {N : Layout B} {C K : Set Cell} {w u : Stroke} {x t : ℝ} {i j : Rod}
variable {s : Slot} {I : Set Slot} {Q : Set Cell} {m : Motion}
variable {p r : Child} {G : Lax610153.Children.Family A N}

private theorem solo (v : m.valid) (eq : m.region = (slice N K s).region)
    (fit : ∀ w ∈ holds N K s, ∀ x, AtBase N.M w.tip.rod x → m.fits w x)
    (inj : Set.InjOn m.time (holds N K s))
    (coh : ∀ i C j Q, fromPort A N K s i C → fromPort A N K s j Q →
      C = Q ∧ (i ≠ j → m.readPort = (A.m C).readPort)) :
    ∃ J, Division A N K s J := by
  let c : Child := ⟨m,holds N K s⟩
  have ready : Ready A N K s c := ⟨v,eq.subset,Set.Subset.rfl,fit,inj,coh⟩
  refine ⟨{c},Set.finite_singleton _,by simp,?_,?_,?_,?_,?_⟩
  · rintro _ rfl
    exact ready
  · simpa [c] using eq
  · rintro _ rfl _ rfl ne
    exact (ne rfl).elim
  · exact fun w hw => ⟨c,rfl,hw⟩
  · rintro _ rfl _ rfl _ _ _
    rfl

/-- Zero or one active continuing port. -/
theorem one_port (hk : K ∈ N.U) (pi : Partition A N K I) (hs : s ∈ I)
    (one : ∀ i C j Q, fromPort A N K s i C → fromPort A N K s j Q → i = j) :
    ∃ J, Division A N K s J := by
  have val := (part_valid (N.valid K hk) (pi.ordered s hs).le).1
  refine solo (m := slice N K s) val rfl (fun _ h _ b => sliced_fit hk h b)
    (part_distinct hk s) ?_
  intro i C j Q p q
  obtain rfl := one i C j Q p q
  exact ⟨pi.single s hs i C Q p q,fun e => (e rfl).elim⟩

/-- Two transferring ports with a common source. The equalities of clock
functions include the interiors of interpolation intervals. -/
theorem shared_source (marks : A.M ⊆ N.M) (hk : K ∈ N.U)
    (pi : Partition A N K I) (hs : s ∈ I)
    (p : fromPort A N K s i C) (q : fromPort A N K s j C) (diff : i ≠ j)
    (prior : ∀ w ∈ holds N K s, past A C w) : ∃ J, Division A N K s J := by
  obtain ⟨m,v,eq,read,time,fit⟩ := common_motion marks hk p q diff prior
  have inj : Set.InjOn m.time (holds N K s) := time.symm ▸ past_distinct p.2.1 prior
  have source {k H} (z : fromPort A N K s k H) : H = C := by
    have ⟨hk',hH,w,hw,lab,_⟩ := z
    exact pi.single s hs k H C z ⟨hk',p.2.1,w,hw,lab,prior w hw⟩
  refine solo v eq fit inj ?_
  intro k H l R a b
  exact ⟨(source a).trans (source b).symm,fun _ => by rw [source a]; exact read⟩

end Lax610153Proofs
