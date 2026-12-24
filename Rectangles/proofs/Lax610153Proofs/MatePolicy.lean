import Lax610153.Versions
import Lax610153Proofs.MixedAvailability
import Lax610153Proofs.IndexTies
import Lax610153Proofs.LiveCount
import Lax610153Proofs.OneStep
import Lax610153Proofs.Excludes
import Lax610153Proofs.EncodedDisjoint
import Lax610153Proofs.FreshEvents
import Lax610153Proofs.KeepTeeth
import Lax610153Proofs.InsertionLoss
import Lax610153Proofs.EmptyVersions
import Lax610153Proofs.UpdateTheorem
import Lax610153Proofs.BoundedAssignments
import Lax610153.Levels
import Lax610153.WindowTests
import Lax610153Proofs.Subpairing

namespace Lax610153Proofs.MateRound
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
open Lax610153.Versions Lax610153.Levels Lax610153.WindowTests

/-- The geometry record uses only the two end omissions. The actual
strips use their own finite-block and mate-contraction decisions. -/
def neutralTests : Tests m s (Fin 1) where
  present := fun _ _ _ _ => False
  word := fun _ _ _ _ _ => 0
  moving := fun _ _ _ _ => False
  index := fun _ _ _ _ => 0

def neutralWindows : Windows m s (Fin 1) := fun _ _ _ => neutralTests

def neutralPolicy : Policy S B m s (Fin 1) :=
  fun _ _ _ _ _ _ _ => neutralWindows

theorem neutral_accept (winner : Tick → Fin m) (choice : Lax610153.Deletions.Choice m s (Fin 1))
    (v : Fin m) (x y : Tick) :
    accept winner neutralTests choice v x y ↔ winner (other x) ≠ v ∧ winner (other y) ≠ v := by
  simp [accept,marked,crossing,neutralTests]

theorem neutral_inserted_eq_prior (F E : System) (U : Systems m) (winner : Tick → Fin m)
    (choice : Lax610153.Deletions.Choice m s (Fin 1)) :
    inserted F E U winner neutralTests choice = prior F E U winner := by
  funext v x y
  simp only [inserted,prior,kept,joined,neutral_accept]

/-- Each eligible tooth is charged only to the omitted versions at
its two actual encoded ends. -/
theorem neutral_losses [DecidableEq ι] (hs : 0 < s)
    (prev : Recorded S B q A.D) (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M)
    (teeth : Rod.bar '' (T.D \ T.M) =
      Rod.bar '' (A.D \ A.M) ∪ S '' ((q.free : Set ι) \ (r'.free : Set ι)))
    (step : GeometricStep S r' d G T H J L) (V : Ranges) (F : System)
    (U : Systems m) (winner : Tick → Fin m) :
    ∃ choice : Lax610153.Deletions.Choice m s (Fin 1),
      let U' := inserted F (fresh G H L V) U winner neutralTests choice
      (∀ v, (losses A T V U' v).Finite) ∧
      (∑ v, (losses A T V U' v).ncard) ≤ 2 * (q.free \ r'.free).card := by
  obtain ⟨fin,count⟩ := assigned_count keep teeth
  change (eligible A T).Finite at fin
  obtain ⟨left,right,actual⟩ := fix_events (eligible_event prev keep marks teeth step V)
  let choice : Lax610153.Deletions.Choice m s (Fin 1) :=
    ⟨fun _ => Equiv.refl _, fun _ => ⟨0,hs⟩⟩
  refine ⟨choice,?_⟩
  intro M
  refine ⟨fun v => fin.subset (fun _ h => h.1),?_⟩
  let l := fun j => winner (other (left j))
  let h := fun j => winner (other (right j))
  have each (v : Fin m) : (losses A T V M v).ncard ≤
      (fin.toFinset.filter (fun j => l j = v ∨ h j = v)).card := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
    intro j hj
    obtain ⟨hit,missing⟩ := hj
    apply Finset.mem_filter.mpr
    refine ⟨fin.mem_toFinset.mpr hit,?_⟩
    by_contra absent
    have accepted := (neutral_accept winner choice v (left j) (right j)).mpr
      ⟨fun he => absent (Or.inl he),fun he => absent (Or.inr he)⟩
    exact missing ((actual j hit).2 _ (Or.inr (Or.inl ⟨(actual j hit).1,accepted⟩)))
  have upper : fin.toFinset.card ≤ (q.free \ r'.free).card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact count
  exact (Finset.sum_le_sum (fun v _ => each v)).trans
    ((insertion_loss fin.toFinset l h).trans (Nat.mul_le_mul_left _ upper))

private theorem admitted_journey (a : Tick) (n : ℕ) {v : Fin m}
    {E : Lax610153.Walks.System} (h : admitted b E p U v a n) :
    ∃ y, journey (U v) n a y := by
  obtain ⟨t,rfl,run,_⟩ := h
  exact ⟨_,follows_journey run⟩

/-- Update common intervals, version relations, actual teeth, and
the local tests for available walks. The inputs are functions on both
copies, so these decisions apply even between consecutive actual events.
Row and strip storage requires additional proofs. -/
theorem choose_neutral_versions [DecidableEq ι] (hm : 0 < m) (hs : 0 < s)
    (old : Record A m s)
    (prev : Recorded S B q A.D) (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M)
    (teeth : Rod.bar '' (T.D \ T.M) =
      Rod.bar '' (A.D \ A.M) ∪ S '' ((q.free : Set ι) \ (r'.free : Set ι)))
    (step : GeometricStep S r' d G T H J L) :
    ∃ out : Record T m s, Progress q r' G H J L old out ∧
      Nonempty (Selection neutralWindows G H J L old out) := by
  have k := keep
  have a := marks
  rw [step.next.drawing] at k
  rw [step.next.marks] at a
  obtain ⟨V,bnd⟩ := bounded_from_old k a step.hulls step.transfer step.pairing old.range
  let F := change G J old.R V
  let E := fresh G H L V
  let O := joined F old.P E
  have large : 1 < base s := by
    have : 0 < s^3 := pow_pos hs _
    unfold base
    omega
  have pos := Nat.zero_lt_one.trans large
  obtain ⟨pr,pair⟩ := walk_update step bnd
  have paired : Paired O := pair _ old.pairs
  obtain ⟨table,number,order⟩ := interval_update keep marks step bnd old.table
  have live := live_interval_count keep marks step old.table
  obtain ⟨score,win,len,ties⟩ := indexed_lengths hm pos old.bound F old.U
  let Z : Tests m s (Fin 1) := neutralTests
  obtain ⟨c,fin,cost⟩ := neutral_losses hs prev keep marks teeth step V F old.U win
  let U := inserted F E old.U win Z c
  let X := admitted (base s) E score U
  have sub (v : Fin m) : Paired (U v) ∧ (∀ x y, U v x y → O x y) :=
    joined_sub paired (old.version v) (old.sub v) (fun _ _ h => h.1)
  have all : ∀ v x y, U v x y → O x y := fun v => (sub v).2
  have excluded : excludes E win U := excludes_winner old.U win Z c (encoded_disjoint step bnd)
  have bound : invariant (base s) X :=
    admitted_invariant pos old.bound bnd.transfer len paired.matching all excluded
  have one : ∀ v x y, U v x y → X v x 1 := by
    apply admit_one large old.single old.version len
    rintro v x y (h|h|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  let out : Record T m s :=
    ⟨V,O,_,U,X,retain_ranges bnd step.next,paired,table,order,fun v => (sub v).1,all,
      fun _ x n h => admitted_journey x n h,one,bound⟩
  have retained : ∀ v j, represented A old.R (old.U v) j → j ∉ discarded T →
      represented T V (U v) j :=
    fun _ _ h ok => represented_mono (fun _ _ e => Or.inl e) (keep_required step keep marks h ok)
  have charged : s * (∑ v, (losses A T V U v).ncard) ≤ (2*s+5*m)*(q.free \ r'.free).card := by
    refine (Nat.mul_le_mul_left s cost).trans ?_
    rw [← Nat.mul_assoc, Nat.mul_comm s 2]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  refine ⟨out,⟨bnd,rfl,pr,live,?_,retained,fin,charged,?_⟩,
    ⟨score,win,len,ties,c,rfl,excluded,rfl⟩⟩
  · change previousSize T + (inherited G J old.D ∪ added G H L).ncard ≤ _
    have combined := step.count
    omega
  · intro j hj
    exact represented_mono (fun _ _ h => Or.inr (Or.inl h))
      (eligible_event prev keep marks teeth step V _ hj)


theorem initial_neutral_level {U : Finset ι} (size : proper B) (input : Free S U B)
    (m : ℕ) (hs : 0 < s) : ∃ h : Level S B m s, h.q = ⟨U,∅⟩ ∧ Initial h.A h.book := by
  obtain ⟨A,book,start⟩ := empty_versions size m hs
  have prev := record_initial input
  rw [← start.rods] at prev
  exact ⟨⟨_,A,book,prev,Or.inl start⟩,rfl,start⟩

section Levels

variable [DecidableEq ι]

/-- A threshold can be run from the empty frame, from an empty state
that was skipped, or from the actual output of another update. -/
theorem advance_neutral_level (hm : 0 < m) (hs : 0 < s)
    (g : Rules ι) (h : Level S B m s)
    (hd : 0 < d) : ∃ k, Advance g neutralPolicy h d k := by
  have restart : Stopped S B g d h.q ∧ Initial h.A h.book ∨
      ∃ (r : State ι) (T : Source B), Relation.ReflTransGen (Step S B g d) h.q r ∧
        Recorded S B r T.D ∧ Stopped S B g d r ∧ h.A.D ⊆ T.D ∧ h.A.M ⊆ T.M ∧ T.M.Nonempty ∧
        Rod.bar '' (T.D \ T.M) = Rod.bar '' (h.A.D \ h.A.M) ∪
          S '' ((h.q.free : Set ι) \ (r.free : Set ι)) ∧
        ∃ (N : Layout B) (G : Lax610153.Children.Family h.A N) (H : Entry → Set ℝ)
          (J L : Entry × Entry → Set ℝ), GeometricStep S r d G T H J L := by
    rcases h.ready with empty|marked
    · have combs : h.q.combs = ∅ := by
        simpa [empty.rods,drawing] using h.recorded.exactUnion.symm
      have eq : (⟨h.q.free,∅⟩ : State ι) = h.q := by
        rw [← combs]
      have first := first_marked empty.rods g hd h.recorded.valid.input
      rw [eq] at first
      exact first.imp_left (fun stop => ⟨stop,empty⟩)
    · exact Or.inr (transfer_step g hd h.recorded marked)
  rcases restart with ⟨stop,empty⟩ | ⟨r,T,path,now,stop,keep,marks,nonempty,teeth,N,G,H,J,L,step⟩
  · exact ⟨h,.refl,stop,Set.Subset.rfl,Set.Subset.rfl,by simp,Or.inl ⟨rfl,empty⟩⟩
  obtain ⟨out,progress,choices⟩ := choose_neutral_versions hm hs h.book
    h.recorded keep marks teeth step
  exact ⟨⟨r,T,out,now,Or.inr nonempty⟩,path,stop,keep,marks,teeth,
    Or.inr ⟨N,G,H,J,L,step,progress,choices⟩⟩

/-- A threshold restart preserves the bound on marked spines plus free segments. -/
theorem bounded_neutral_restart (hm : 0 < m) (hs : 0 < s) (g : Rules ι)
    (h : Level S B m s) (hd : 0 < d) :
    ∃ k, Advance g neutralPolicy h d k ∧
      k.A.M.ncard + k.q.free.card ≤ h.A.M.ncard + h.q.free.card := by
  obtain ⟨r, D, M, path, keep, marks, now, stop, sp, teeth, budget⟩ :=
    bounded_assignments g hd h.recorded h.A.plan.spines
  by_cases ne : M.Nonempty
  · obtain ⟨N, eD, eM⟩ := layout_of_marked h.A.plan.size now.diagram sp ne
    subst D M
    obtain ⟨G, T, H, J, L, step⟩ := geometric_transfer hd h.recorded keep marks now stop teeth
    have recorded : Recorded S B r T.D := by
      rw [step.next.drawing]
      exact now
    have keeps : h.A.D ⊆ T.D := by
      rw [step.next.drawing]
      exact keep
    have marked : h.A.M ⊆ T.M := by
      rw [step.next.marks]
      exact marks
    have nonempty : T.M.Nonempty := by
      rw [step.next.marks]
      exact ne
    have assigned : Rod.bar '' (T.D \ T.M) =
        Rod.bar '' (h.A.D \ h.A.M) ∪ S '' ((h.q.free : Set ι) \ (r.free : Set ι)) := by
      rw [step.next.drawing, step.next.marks]
      exact teeth
    obtain ⟨out, progress, choices⟩ := choose_neutral_versions hm hs h.book
      h.recorded keeps marked assigned step
    refine ⟨⟨r, T, out, recorded, Or.inr nonempty⟩,
      ⟨path, stop, keeps, marked, assigned, Or.inr ⟨N, G, H, J, L, step, progress, choices⟩⟩, ?_⟩
    change T.M.ncard + r.free.card ≤ _
    rwa [step.next.marks]
  · have empty := h.ready.resolve_right (fun someMark => ne (someMark.mono marks))
    have noMarks : M = ∅ := Set.not_nonempty_iff_eq_empty.mp ne
    have noRods : D = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨j, hj, _, _⟩ := sp.tooth i hi
      rw [noMarks] at hj
      exact hj
    have noneAssigned : S '' ((h.q.free : Set ι) \ (r.free : Set ι)) = ∅ := by
      simpa [empty.rods, noRods] using teeth.symm
    have kept : h.q.free ⊆ r.free := by
      intro i hi
      by_contra missing
      have consumed : S i ∈ S '' ((h.q.free : Set ι) \ (r.free : Set ι)) :=
        Set.mem_image_of_mem _ ⟨hi, missing⟩
      rw [noneAssigned] at consumed
      exact consumed
    have bound : r.free.card ≤ h.q.free.card := by
      simpa [noMarks, empty.marks] using budget
    have freeEq : r.free = h.q.free := (Finset.eq_of_subset_of_card_le kept bound).symm
    have oldCombs : h.q.combs = ∅ := by
      simpa [drawing, empty.rods] using h.recorded.exactUnion.symm
    have newCombs : r.combs = ∅ := by
      simpa [drawing, noRods] using now.exactUnion.symm
    have stateEq : r = h.q := congrArg₂ State.mk freeEq (newCombs.trans oldCombs.symm)
    exact ⟨h, ⟨.refl, stateEq ▸ stop, Set.Subset.rfl, Set.Subset.rfl, by simp,
      Or.inl ⟨rfl, empty⟩⟩, le_rfl⟩

/-- Construct the recorded geometry at every threshold. -/
theorem all_neutral_levels (hm : 0 < m) (hs : 0 < s)
    (g : Rules ι) (h : Level S B m s) (ds : List ℕ) (hd : ∀ d ∈ ds, 0 < d) :
    ∃ k total, Run g neutralPolicy h ds k total := by
  induction ds generalizing h with
  | nil => exact ⟨h,0,.nil _⟩
  | cons d ds ih =>
    obtain ⟨k,step,_⟩ := bounded_neutral_restart hm hs g h (hd d (by simp))
    obtain ⟨t,n,run⟩ := ih k fun _ hx => hd _ (List.mem_cons_of_mem d hx)
    exact ⟨t,_,.cons step run⟩

end Levels

end Lax610153Proofs.MateRound
