import Lax610153Proofs.JoinPairs
import Lax610153Proofs.GeometricTransfer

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

private theorem one_stamp {x y : Copy}
    (bnd : Bounded G H J L R' V) (hx : live G.U G.ports V x) (hy : live G.U G.ports V y)
    (h : stamp V x = stamp V y) : x = y := by
  obtain ⟨⟨C,i⟩,a⟩ := x
  obtain ⟨⟨K,j⟩,b⟩ := y
  have eq : C = K := congrArg (fun z : Tick => z.1.1) h
  have et : a = b := congrArg (fun z : Tick => z.1.2) h
  subst K b
  have e : i = j := bnd.current.injective C hx.1.1 hx.1.2 hy.1.2 (congrArg Prod.snd h)
  subst j
  rfl

theorem walk_update (step : GeometricStep S q d G T H J L) (bnd : Bounded G H J L R' V) :
    Projects (change G J R' V) ∧
    ∀ P, Paired P → Paired (joined (change G J R' V) P (fresh G H L V)) := by
  refine ⟨project_steps bnd.transfer bnd.positions,fun P old =>
    join_pairs bnd.transfer bnd.pairing ?_ ?_ old⟩
  · rintro a b c ⟨x,y,p,u,_⟩ ⟨z,w,r,_,v⟩
    have e := one_stamp bnd (bnd.pairsIn _ _ p).1 (bnd.pairsIn _ _ r).2 (u.trans v.symm)
    subst w
    have f : (physical x.1).2 = true := p.1.2.2.2.2.1
    have g : (physical x.1).2 = false := r.1.2.2.2.2.2.1
    exact Bool.noConfusion (f.symm.trans g)
  · rintro a b c ⟨x,y,p,_,u⟩ (⟨z,w,r,v,_⟩ | ⟨z,w,r,_,v⟩)
    · exact (step.exclusive _ _ _ _ p r).1
        (one_stamp bnd (bnd.linksIn _ _ p).2 (bnd.pairsIn _ _ r).1 (u.trans v.symm))
    · exact (step.exclusive _ _ _ _ p r).2
        (one_stamp bnd (bnd.linksIn _ _ p).2 (bnd.pairsIn _ _ r).2 (u.trans v.symm))

/-- Old pairs are arbitrary. Only pairs with both copies transferred
are carried forward. All new pairs are then added in both directions. -/
theorem common_update (step : GeometricStep S q d G T H J L) :
    ∃ R' V, Bounded G H J L R' V ∧ Projects (change G J R' V) ∧
      ∀ P, Paired P → Paired (joined (change G J R' V) P (fresh G H L V)) ∧
        ∀ n, PartialMatching (journey (joined (change G J R' V) P (fresh G H L V)) n) := by
  obtain ⟨R',V,bnd⟩ := step.bounded
  obtain ⟨proj,add⟩ := walk_update step bnd
  exact ⟨R',V,bnd,proj,fun P old => ⟨add P old,journey_matching (add P old).matching⟩⟩

end Lax610153Proofs
