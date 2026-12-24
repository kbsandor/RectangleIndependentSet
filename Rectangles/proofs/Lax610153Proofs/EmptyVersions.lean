import Lax610153.Versions
import Lax610153Proofs.FirstMarked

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

theorem empty_versions (size : proper B) (m : ℕ) (hs : 0 < s) :
    ∃ (A : Source B) (start : Record A m s), Initial A start := by
  obtain ⟨A,eD,eM,eE,eU,eP,em⟩ := empty_source size
  let R : Ranges := ⟨fun _ => B.y.lo,fun _ => B.y.hi,fun _ => false⟩
  let empty : Lax610153.Walks.System := fun _ _ => False
  let X : ListOfWalks m := fun _ a n =>
    n = 0 ∧ a.1.1 = {B} ∧ a.1.2 ∈ Set.Icc B.y.lo B.y.hi
  have range : Within A.U A.P (carried A.M A.E) A.m (fun z => port z.1 z.2) R := by
    rw [eE,eP,em]
    refine ⟨fun _ _ => size.2,fun _ _ _ hw => hw.1.elim,
      fun _ h => h.2.elim,?_,fun _ _ => Set.injOn_empty _⟩
    intro C hc t ht
    exact Set.eq_empty_iff_forall_notMem.mpr (fun _ h => ht h.2.2)
  have pairs : Paired empty :=
    ⟨fun _ _ h => h.elim,⟨fun _ _ _ h => h.elim,fun _ _ _ h => h.elim⟩,fun _ h => h⟩
  have arcs : Presentation A R empty ∅ :=
    ⟨Set.finite_empty,fun _ h => h.elim,fun _ h => h.elim,by simp [directed,empty]⟩
  have order : increasingReturns empty := by
    intro n a b ha _ _ _
    cases n with
    | zero => rfl
    | succ n => exact (ha 0 (Nat.succ_pos _)).elim
  have one : invariant (base s) X := by
    intro a n W ne h
    obtain ⟨v,hv⟩ := ne
    rw [(h v hv).1]
    exact pow_pos (Nat.mul_pos (by decide) (pow_pos hs _)) _
  have runs : ∀ v a n, X v a n → ∃ y, journey empty n a y := by
    rintro v a n ⟨rfl,_,_⟩
    exact ⟨a,rfl⟩
  let start : Record A m s :=
    ⟨R,empty,∅,fun _ => empty,X,range,pairs,arcs,order,fun _ => pairs,
      fun _ _ _ h => h,runs,fun _ _ _ h => h.elim,one⟩
  refine ⟨A,start,eD,eM,eE,eU,eP,em,?_,⟨rfl,rfl⟩,?_,?_,fun _ _ _ h => h,
    fun _ _ _ => Iff.rfl,rfl,?_⟩
  · exact ⟨fun _ => {({B},Set.Icc B.y.lo B.y.hi)},fun _ => ⟨rfl,Set.ncard_singleton _⟩⟩
  · change ((A.m {B}).part B.y.lo B.y.hi).region = boxSet B
    rw [em]
    simp only [Motion.part,clip,min_eq_left size.2.le,max_self,min_self,max_eq_right size.2.le,
      Motion.region,if_pos size.2]
    rfl
  · intro t d
    simp [dummy,eP]
  · simp [previousSize,eU,eE,missed]

theorem empty_invariant {A : Source B} (r : Record A m s) (h : Initial A r) :
    (∀ a b, ¬r.P a b) ∧ (∀ v, ∀ a, ∀ n, r.X v a n → n = 0) ∧
      (∀ j, j ∉ discarded A) := by
  refine ⟨?_,fun v a n x => ((h.start v a n).mp x).1,?_⟩
  · intro a b
    rw [r.table.graph,h.common]
    simp [directed]
  · simp [discarded,missed,h.strokes]

end Lax610153Proofs
