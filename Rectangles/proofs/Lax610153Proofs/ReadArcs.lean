import Lax610153.Orientation
import Lax610153Proofs.GeometricTransfer
import Lax610153Proofs.ClockSign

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
open Lax610153.Orientation

theorem same_index
    (range : Within A.U A.P (carried A.M A.E) A.m (fun z => port z.1 z.2) V)
    {i j : Entry} (hi : i ∈ entries A.U A.P) (hj : j ∈ entries A.U A.P)
    (eq : sameCopy (readAt A V i x) (readAt A V j t)) : i = j := by
  obtain ⟨C,i⟩ := i
  obtain ⟨K,j⟩ := j
  have ck : C = K := eq.1
  subst K
  exact Prod.ext rfl (range.injective C hi.1 hi.2 hj.2 eq.2)

theorem read_unique
    (range : Within A.U A.P (carried A.M A.E) A.m (fun z => port z.1 z.2) V)
    {i j : Entry} (hi : i ∈ entries A.U A.P) (hj : j ∈ entries A.U A.P)
    (eq : readAt A V i x = readAt A V j t) : i = j ∧ x = t := by
  have e := same_index range hi hj
    (show sameCopy (readAt A V i x) (readAt A V j t) by rw [eq]; exact ⟨rfl,rfl⟩)
  subst j
  exact ⟨rfl,((A.timed.schedule i.1 hi.1).clocks i.2 hi.2).bij.1
    (congrArg (fun z : Tick => z.1.2) eq)⟩

/-- The common graph has one physical parameter at both ends,
including on the inherited part and on a single-point interval. -/
theorem arc_sides (table : Presentation A V P D) (edge : P a b) :
    ∃ i ∈ entries A.U A.P, ∃ j ∈ entries A.U A.P, i.2 = j.2 ∧
      (physical i).2 ≠ (physical j).2 ∧
      ∃ t, readAt A V i t = a ∧ readAt A V j t = b := by
  rcases (table.graph _ _).mp edge with ⟨e,h,t,_,l,r⟩ | ⟨e,h,t,_,l,r⟩
  · have v := table.valid e h
    exact ⟨e.pos,v.hi,e.neg,v.lo,v.axis,by rw [v.high,v.low]; decide,t,l,r⟩
  · have v := table.valid e h
    exact ⟨e.neg,v.lo,e.pos,v.hi,v.axis.symm,by rw [v.high,v.low]; decide,t,r,l⟩

theorem pairing_sign (table : Presentation T V P D)
    (range : Within T.U T.P (carried T.M T.E) T.m (fun z => port z.1 z.2) V)
    {f : Set Cell → Bool → Bool}
    (signs : ∀ e ∈ entries T.U T.P, f e.1 (V.index e) = sense (T.m e.1) e)
    (a b c d : Tick) (h : P a b) (g : P c d)
    (ac : sameCopy a c) (bd : sameCopy b d) :
    before (f a.1.1 a.2) a.1.2 c.1.2 ↔ before (f b.1.1 b.2) d.1.2 b.1.2 := by
  obtain ⟨i,hi,j,hj,rod,dir,t,rfl,rfl⟩ := arc_sides table h
  obtain ⟨k,hk,l,hl,_,_,u,rfl,rfl⟩ := arc_sides table g
  obtain rfl := same_index range hi hk ac
  obtain rfl := same_index range hj hl bd
  change before (f i.1 (V.index i)) (priorReading T i t) (priorReading T i u) ↔
    before (f j.1 (V.index j)) (priorReading T j u) (priorReading T j t)
  rw [signs i hi,signs j hj,priorReading,priorReading,clock_sign,clock_sign,rod]
  cases j.2.bar.vertical <;> cases e : (physical i).2 <;>
    cases g : (physical j).2 <;> simp [e,g,ccw,before] at dir ⊢

theorem interval_maps (table : Presentation T V P D) (he : e ∈ D) :
    Correspondence (priorReading T e.pos) (priorReading T e.neg) e.span := by
  have v := table.valid _ he
  obtain ⟨l,r,h,rfl'⟩ := v.closed
  have hull : Hull e.span e.span :=
    ⟨Set.Subset.rfl,Or.inr ⟨l,by rw [rfl']; exact ⟨le_rfl,h⟩,
      r,by rw [rfl']; exact ⟨h,le_rfl⟩,h,rfl'⟩⟩
  exact hull_time (motion_port (T.valid _ v.hi.1) _) (motion_port (T.valid _ v.lo.1) _) hull

end Lax610153Proofs
