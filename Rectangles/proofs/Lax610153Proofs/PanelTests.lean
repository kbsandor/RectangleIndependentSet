import Lax610153Proofs.CommonPreimages
import Lax610153Proofs.PanelSums
import Lax610153Proofs.DoubleTests
import Lax610153Proofs.PullOverlap
import Lax610153Proofs.Atoms
import Lax610153Proofs.ArrivalDisjoint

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

private theorem shared_is_interval (tr : Transfers G H J) {p : Link × Link}
    (dp : p ∈ doubles G J V) : interval (shared G J p) := by
  obtain ⟨a,b,_,_,_,ne⟩ := dp
  have h := tr.intervals _ a
  have shape : interval (J p.1) := by
    obtain ⟨l,_,r,_,lr,eq⟩ := h.1.2.resolve_left h.2.1.ne_empty
    exact ⟨l,r,lr,eq⟩
  have entry := active_link a
  exact pull_overlap (motion_port (A.valid _ a.2.2.2.1) _)
    (motion_port (G.ready _ entry.1).valid _) shape (time_intervals tr b).2 ne

private theorem panel_pieces (tr : Transfers G H J) (bnd : Bounded G H J L R' V)
    (fin : (doubles G J V).Finite) (C : Set Cell) (hc : C ∈ A.U) :
    ∃ I : Set (Set ℝ), (I.Finite ∧
        I.ncard ≤ 4*{z ∈ links G | z.1.1 = C}.ncard +
          4*{z ∈ doubles G J V | z.1.1.1 = C}.ncard + 3) ∧
      (∀ W ∈ I, W.Nonempty ∧ W.OrdConnected) ∧ I.PairwiseDisjoint id ∧
      ⋃₀ I = Set.Icc (R'.lo C) (R'.hi C) ∧
      (∀ W ∈ I, ∀ z ∈ links G, z.1.1 = C → W ⊆ departs A J z ∨ Disjoint W (departs A J z)) ∧
      (∀ W ∈ I, ∀ x ∈ W, ∀ y ∈ W, together (change G J R' V) (C,x) ↔
        together (change G J R' V) (C,y)) := by
  let U := {z ∈ links G | z.1.1 = C}
  let M := {p ∈ doubles G J V | p.1.1.1 = C}
  let S := departs A J '' U ∪ shared G J '' M
  have fu : U.Finite := tr.finite.subset (fun _ h => h.1)
  have fm : M.Finite := fin.subset (fun _ h => h.1)
  have fs : S.Finite := (fu.image _).union (fm.image _)
  have count : S.ncard ≤ U.ncard + M.ncard :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add (Set.ncard_image_le fu) (Set.ncard_image_le fm))
  have ok : ∀ W ∈ S, interval W := by
    rintro _ (⟨z,hz,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact (time_intervals tr hz.1).1
    · exact shared_is_interval tr hp.1
  obtain ⟨I,fi,n,each,apart,cover,constant⟩ := atoms (bnd.old.range C hc) fs id ok
  refine ⟨I,⟨fi,n.trans ?_⟩,each,apart,cover,?_,?_⟩
  · change 4*S.ncard + 3 ≤ 4*U.ncard + 4*M.ncard + 3
    omega
  · intro W hw z hz eq
    exact constant W hw _ (Or.inl (Set.mem_image_of_mem _ (show z ∈ U from ⟨hz,eq⟩)))
  · intro W hw x hx y hy
    have carry (u v) (hu : u ∈ W) (hv : v ∈ W)
        (h : together (change G J R' V) (C,u)) : together (change G J R' V) (C,v) := by
      obtain ⟨p,hp,eq,hit⟩ := (together_iff bnd C u).mp h
      have mem : shared G J p ∈ S :=
        Or.inr (Set.mem_image_of_mem _ (show p ∈ M from ⟨hp,eq⟩))
      have sub := (constant W hw _ mem).resolve_right
        (fun dis => Set.disjoint_left.mp dis hu hit)
      exact (together_iff bnd C v).mpr ⟨p,hp,eq,sub hv⟩
    exact ⟨carry x y hx hy,carry y x hy hx⟩

/-- Lines 593–597. These are partitions of the old panel times before
pullback into the common coordinate of a strip. -/
theorem panel_tests (tr : Transfers G H J) (bnd : Bounded G H J L R' V) :
    ∃ I, TestPartition G J R' V I := by
  obtain ⟨fin,bound⟩ := double_tests tr.finite (fun _ h => (time_intervals tr h).2)
    (arrival_disjoint bnd)
  choose! I count each apart cover link same using panel_pieces tr bnd fin
  obtain ⟨fi,n⟩ := panel_sums A.finite tr.finite fin (fun z => z.1.1)
    (fun p => p.1.1.1) I count
  exact ⟨I,each,apart,cover,link,same,fi,by omega⟩

end Lax610153Proofs
