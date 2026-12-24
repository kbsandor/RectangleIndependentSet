import Lax610153.Orientation
import Lax610153Proofs.AxisBanks
import Lax610153Proofs.EndpointChoices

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

private theorem on_axis (hc : C ∈ G.U) (hi : i ∈ G.ports C) :
    match (G.part C).m with
    | .flat v _ _ _ _ => i.bar.vertical = v
    | .bent _ a _ _ _ => (physical (C,i)).2 = sign a i.bar.vertical := by
  obtain ⟨hk,w,hw,lab⟩ := hi
  have parent := G.parent C hc
  have held := ((G.ready C hc).assigned hw).1
  obtain ⟨axis,base,supp⟩ := held_base parent held hk lab
  have fit := (G.ready C hc).fits w hw _ base
  obtain ⟨j,hj,eq,_,bank⟩ := child_base_witness hc hw
  have same := N.plan.spines.labels (N.til.portData _ parent _ hj.1).1
    (N.til.portData _ parent _ hk).1 (eq.trans lab.symm)
  subst j
  cases h : (G.part C).m with
  | flat v l r b t =>
    rw [h] at fit
    rw [← axis,fit.1,Bool.not_not]
  | bent o a l r f =>
    rw [h] at fit
    rw [bank,← axis]
    exact fit.2.1

/-- On a bent sweep the sign in counterclockwise order is opposite
for the two axes, independently of the reflection. -/
private theorem reflected_signs (a : Dir) (v w : Bool) (ne : v ≠ w) :
    (sign a (!v) == ccw v (sign a v)) ≠ (sign a (!w) == ccw w (sign a w)) := by
  obtain ⟨x,y⟩ := a
  cases v <;> cases w <;> cases x <;> cases y <;> simp_all [sign,ccw]

theorem port_signs (hc : C ∈ G.U) :
    Set.InjOn (fun i => sense (G.part C).m (C,i)) (G.ports C) := by
  intro i hi j hj eq
  by_contra ne
  have axis := on_axis hc hi
  have axis' := on_axis hc hj
  have apart (h : i.bar.vertical = j.bar.vertical) : (physical (C,i)).2 ≠ (physical (C,j)).2 := by
    rw [child_bank hc hi,child_bank hc hj]
    exact parallel_banks (G.parent C hc) hi.1 hj.1 ne h
  cases hm : (G.part C).m with
  | flat v l r b t =>
    rw [hm] at axis axis' eq
    have diff := apart (axis.trans axis'.symm)
    simp only [sense,rising,axis,axis',ccw] at eq
    cases v <;> cases e : (physical (C,i)).2 <;> cases f : (physical (C,j)).2 <;>
      simp [e,f] at eq diff
  | bent o a l r f =>
    rw [hm] at axis axis' eq
    have diff : i.bar.vertical ≠ j.bar.vertical := by
      intro h
      apply apart h
      rw [axis,axis',h]
    simp only [sense,rising,axis,axis'] at eq
    exact reflected_signs a _ _ diff eq

theorem indexed_signs (next : Next G T)
    (range : Within T.U T.P (carried T.M T.E) T.m (fun z => port z.1 z.2) V) :
    ∃ f : Set Cell → Bool → Bool, (∀ C b, f C (!b) = !(f C b)) ∧
      ∀ e ∈ entries T.U T.P, f e.1 (V.index e) = sense (T.m e.1) e := by
  let U (C : Set Cell) := {i | C ∈ T.U ∧ i ∈ T.P C}
  have inj (C) : Set.InjOn (fun i => V.index (C,i)) (U C) :=
    fun _ hi _ hj eq => range.injective C hi.1 hi.2 hj.2 eq
  have dif (C) : Set.InjOn (fun i => sense (T.m C) (C,i)) (U C) := by
    intro i hi j hj eq
    have hc := hi.1
    have p := hi.2
    have r := hj.2
    rw [next.ports] at p r
    rw [next.groups] at hc
    rw [next.motions] at eq
    exact port_signs hc p r eq
  obtain ⟨f,a,b⟩ := two_signs U _ _ inj dif
  exact ⟨f,a,fun e h => b e.1 e.2 h⟩

end Lax610153Proofs
