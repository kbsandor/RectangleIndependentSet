import Lax610153.PositionTests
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
variable {G : Lax610153.Children.Family A N}
variable {z y : Entry × Entry} {H : Entry → Set ℝ}
variable {ι : Type} {S : ι → Segment} {q r' : State ι} {g : Rules ι} {d : ℕ}
variable {J L : Entry × Entry → Set ℝ} {T : Source B}

open Lax610153.Walks
variable {R' V : Ranges} {P : Lax610153.Walks.System}

open Lax610153.Required
open Lax610153.Intervals
variable {D D' : Set Arc} {e e' : Arc} {a c : Tick}
open Lax610153.Orientation
open Lax610153.Availability Lax610153.Deletions
open scoped Classical
variable {m s b : ℕ} {U U' : Systems m} {X : ListOfWalks m} {p : Scores m}
variable {winner : Tick → Fin m} {α : Type} [LinearOrder α] {Z : Tests m s α}
open Lax610153.Versions
open Lax610153.PositionTests

/-- Switching the reference end of the test from the source to the
destination uses injectivity on the two copies. -/
private theorem joint_iff {F : Lax610153.Walks.System}
    (h : PartialMatching F) (u : Set Cell × ℝ) :
    together F u ↔ ∃ (v : Set Cell × ℝ) (l r : Bool), F (u,l) (v,true) ∧ F (u,r) (v,false) := by
  constructor
  · rintro ⟨v,l,r,f,g⟩
    cases l <;> cases r
    · exact Bool.noConfusion (congrArg Prod.snd (h.2 _ _ _ f g))
    · exact ⟨v,false,true,g,f⟩
    · exact ⟨v,true,false,f,g⟩
    · exact Bool.noConfusion (congrArg Prod.snd (h.2 _ _ _ f g))
  · rintro ⟨v,l,r,f,g⟩
    cases l <;> cases r
    · exact Bool.noConfusion (congrArg Prod.snd (h.1 _ _ _ f g))
    · exact ⟨v,false,true,g,f⟩
    · exact ⟨v,true,false,f,g⟩
    · exact Bool.noConfusion (congrArg Prod.snd (h.1 _ _ _ f g))

private theorem link_at (R V : Ranges) (hz : z ∈ links G) (hx : x ∈ J z) :
    change G J R V ((z.1.1,priorReading A z.1 x),R.index z.1)
      ((z.2.1,G.clockAt z.2 x),V.index z.2) :=
  ⟨(z.1,priorReading A z.1 x),(z.2,G.clockAt z.2 x),⟨hz,x,hx,rfl,rfl⟩,rfl,rfl⟩

private theorem get_link (h : change G J R' V a c) :
    ∃ z ∈ links G, ∃ t ∈ J z, z.1.1 = a.1.1 ∧ priorReading A z.1 t = a.1.2 ∧
      R'.index z.1 = a.2 ∧ z.2.1 = c.1.1 ∧ G.clockAt z.2 t = c.1.2 ∧ V.index z.2 = c.2 := by
  obtain ⟨⟨i,u⟩,⟨j,v⟩,⟨h,t,ht,e,f⟩,rfl,rfl⟩ := h
  exact ⟨(i,j),h,t,ht,rfl,e,rfl,rfl,f,rfl⟩

theorem on_departure (C : Set Cell) (t : ℝ) (l : Bool) :
    (∃ c, change G J R' V ((C,t),l) c) ↔
    ∃ z ∈ links G, z.1.1 = C ∧ R'.index z.1 = l ∧ t ∈ departs A J z := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨z,hz,x,hx,p,q,r,_⟩ := get_link h
    exact ⟨z,hz,p,r,x,hx,q⟩
  · rintro ⟨z,hz,rfl,rfl,x,hx,rfl⟩
    exact ⟨_,link_at R' V hz hx⟩

/-- Pull the destination overlap back on just one link. Coherence
proves that this is also its preimage on the other link. -/
theorem together_iff (bnd : Bounded G H J L R' V) (C : Set Cell) (t : ℝ) :
    together (change G J R' V) (C,t) ↔
      ∃ p ∈ doubles G J V, p.1.1.1 = C ∧ t ∈ shared G J p := by
  rw [joint_iff (F := change G J R' V) bnd.transfer]
  constructor
  · rintro ⟨v,l,r,f,g⟩
    obtain ⟨z,hz,x,hx,cell,time,_,dest,atX,yes⟩ := get_link f
    obtain ⟨y,hy,u,hu,_,_,_,otherDest,atU,no⟩ := get_link g
    have site : G.clockAt z.2 x ∈ arrives G J y := ⟨u,hu,atU.trans atX.symm⟩
    exact ⟨(z,y),⟨hz,hy,yes,no,dest.trans otherDest.symm,_,⟨x,hx,rfl⟩,site⟩,cell,
      x,⟨hx,site⟩,time⟩
  · rintro ⟨⟨z,y⟩,⟨hz,hy,yes,no,dest,_⟩,cell,x,⟨hx,u,hu,eq⟩,time⟩
    change V.index z.2 = true at yes
    change V.index y.2 = false at no
    change z.1.1 = C at cell
    change priorReading A z.1 x = t at time
    have pos : (z.2.1,G.clockAt z.2 x) = (y.2.1,G.clockAt y.2 u) :=
      Prod.ext dest (Eq.symm eq)
    have f := link_at R' V hz hx
    have g := link_at R' V hy hu
    have src : (z.1.1,priorReading A z.1 x) = (y.1.1,priorReading A y.1 u) :=
      bnd.positions _ _ _ _ f g pos
    rw [yes] at f
    rw [no,← pos,← src] at g
    subst C t
    exact ⟨_,_,_,f,g⟩

end Lax610153Proofs
