import Lax610153Proofs.InheritedApart
import Lax610153Proofs.InheritedBound
import Lax610153Proofs.FreshArcs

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
open Lax610153.TimeRanges Lax610153.Update
open Lax610153.Subdivision Lax610153.Children Lax610153.Refinement

variable {B R : Cell} {A : Source B} {N : Layout B} {C K : Set Cell} {w u : Stroke} {x t : ℝ} {i j : Rod}
variable {s : Slot} {I : Set Slot} {Q : Set Cell} {m : Motion}
variable {p r : Child} {G : Lax610153.Children.Family A N}
variable {z y : Entry × Entry} {H : Entry → Set ℝ}
variable {ι : Type} {S : ι → Segment} {q r' : State ι} {g : Rules ι} {d : ℕ}
variable {J L : Entry × Entry → Set ℝ} {T : Source B}

open Lax610153.Walks
variable {R' V : Ranges} {P : Lax610153.Walks.System}

open Lax610153.Required
open Lax610153.Intervals
variable {D D' : Set Arc} {e e' : Arc} {a b c : Tick}

private theorem closed_meet {U V : Set ℝ} (a : interval U) (b : interval V)
    (ne : (U ∩ V).Nonempty) : interval (U ∩ V) := by
  obtain ⟨l,r,_,rfl⟩ := a
  obtain ⟨p,q,_,rfl⟩ := b
  rw [Set.Icc_inter_Icc] at ne ⊢
  exact ⟨_,_,Set.nonempty_Icc.mp ne,rfl⟩

private theorem link_span (tr : Transfers G H J) (hz : z ∈ links G) : interval (J z) := by
  obtain ⟨h,ne,_⟩ := tr.intervals z hz
  rcases h.2 with eq | ⟨l,_,r,_,le,eq⟩
  · exact (ne.ne_empty eq).elim
  exact ⟨l,r,le,eq⟩

theorem link_separation (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M)
    (bh : BaseIntervals G H) (tr : Transfers G H J) :
    ∀ z ∈ links G, ∀ y ∈ links G, z.1.2 = y.1.2 → (physical z.1).2 = (physical y.1).2 →
      z ≠ y → Disjoint (J z) (J y) := by
  intro z hz y hy eq side ne
  have key : physical z.2 = physical y.2 :=
    (link_overlap keep marks hz).2.1.symm.trans
      ((show physical z.1 = physical y.1 from Prod.ext eq side).trans
        (link_overlap keep marks hy).2.1)
  exact (bh.disjoint _ (active_link hz) _ (active_link hy) key
    (fun e => ne (link_injective G hz hy e))).mono
      (tr.intervals _ hz).2.2.2.1 (tr.intervals _ hy).2.2.2.1

theorem inherited_valid (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M)
    (step : GeometricStep S q d G T H J L) (table : Presentation A R' P D) :
    ∀ e ∈ inherited G J D, ValidArc T e ∧ e.pos.2 ∈ A.M := by
  rintro _ ⟨⟨⟨e,z⟩,y⟩,⟨he,hz,hy,hp,hn,any⟩,rfl⟩
  change e.pos = z.1 at hp
  change e.neg = y.1 at hn
  have v := table.valid e he
  have pos := active_link hz
  have neg := active_link hy
  have old := (A.portData _ v.hi.1 _ v.hi.2).1
  have first : z.2.2 = e.pos.2 := hz.2.1.symm.trans (congrArg Prod.snd hp.symm)
  have last : y.2.2 = e.neg.2 := hy.2.1.symm.trans (congrArg Prod.snd hn.symm)
  have fromLeft := (congrArg Prod.snd (link_overlap keep marks hz).2.1.symm)
  have fromRight := (congrArg Prod.snd (link_overlap keep marks hy).2.1.symm)
  rw [← hp,v.high] at fromLeft
  rw [← hn,v.low] at fromRight
  have sub (k) (hk : k ∈ links G) := (step.transfer.intervals _ hk).2.2.2.1.trans
    (interior_hull step.hulls (active_link hk))
  refine ⟨⟨?_,?_,first.trans (v.axis.trans last.symm),fromLeft,fromRight,?_,?_⟩,first.symm ▸ old⟩
  · rw [step.next.groups,step.next.ports]
    exact pos
  · rw [step.next.groups,step.next.ports]
    exact neg
  · have non : ((e.span ∩ J z) ∩ J y).Nonempty := any
    exact closed_meet (closed_meet v.closed (link_span step.transfer hz)
      (non.mono Set.inter_subset_left)) (link_span step.transfer hy) non
  · exact fun _ h => ⟨sub _ hz h.1.2,sub _ hy h.2⟩

end Lax610153Proofs
