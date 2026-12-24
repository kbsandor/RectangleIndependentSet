import Lax610153Proofs.FamilyGrid
import Lax610153Proofs.SliceBoxes
import Lax610153Proofs.MotionParts
import Lax610153.Versions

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

/-- Boundary complexity at lines 784–785 for an arbitrary finite list
of actual time intervals. No disjointness is needed. Idle intervals
may be included in the count. -/
theorem slice_complexity {δ : Type} (A : Source B)
    (W : Set δ) (fin : W.Finite) (host : δ → Set Cell) (l r : δ → ℝ)
    (valid : ∀ i ∈ W, host i ∈ A.U ∧ l i ≤ r i) :
    let P := ⋃ i ∈ W, ((A.m (host i)).part (l i) (r i)).region
    IsRegion P ∧ sides P ≤ 32 * W.ncard^2 := by
  let M (i : δ) := (A.m (host i)).part (l i) (r i)
  obtain ⟨F,small,n,properBoxes,eq⟩ := slice_boxes W fin M
    (fun i hi => (part_valid (A.valid _ (valid i hi).1) (valid i hi).2).1)
  obtain ⟨reg,bound⟩ := family_grid F small properBoxes
  rw [eq] at reg bound
  refine ⟨reg,bound.trans ?_⟩
  calc
    _ ≤ 8 * (2 * W.ncard)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n _)
    _ = 32 * W.ncard^2 := by ring

/-- A number of successive time intervals can be merged without
changing the swept region. -/
theorem merge_slices (A : Source B) (hc : C ∈ A.U) (t : ℕ → ℝ) (mono : Monotone t)
    (n : ℕ) :
    (⋃ i ∈ Finset.range (n+1), ((A.m C).part (t i) (t (i+1))).region) =
      ((A.m C).part (t 0) (t (n+1))).region := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one,Finset.set_biUnion_insert,ih,Set.union_comm]
    exact part_join (A.valid C hc) (mono (Nat.zero_le _)) (mono (Nat.le_succ _))

end Lax610153Proofs
