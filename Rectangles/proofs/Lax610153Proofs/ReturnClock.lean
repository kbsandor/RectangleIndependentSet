import Lax610153Proofs.PairingIntervals
import Lax610153Proofs.MatePolicy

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

private theorem shift_clock (z : ℝ) : Clock (fun x : ℝ => x+z) := by
  refine ⟨⟨fun x y eq => add_right_cancel eq, fun y => ⟨y-z,sub_add_cancel _ _⟩⟩,
    Or.inl (fun x y lt => add_lt_add_left lt _),continuous_id.add continuous_const,?_⟩
  exact ⟨{(1,z)},fun t => ⟨(1,z),by simp,one_ne_zero,by simp⟩⟩

/-- A single step on fixed outgoing copies extends to an entire
clock. The common spine parameter is read in the two panel clocks. -/
theorem step_clock (r : Record A m s) {a b : Tick} (ab : r.P a b) :
    ∃ k : ℝ → ℝ, Clock k ∧ ∀ x y, r.P x y → sameCopy a x → sameCopy b y → k x.1.2 = y.1.2 := by
  obtain ⟨i,hi,j,hj,_,_,t,rfl,rfl⟩ := arc_sides r.table ab
  have left : Clock (priorReading A i) := (A.timed.schedule _ hi.1).clocks _ hi.2
  have right : Clock (priorReading A j) := (A.timed.schedule _ hj.1).clocks _ hj.2
  refine ⟨_,clock_comp (clock_inv left) right,?_⟩
  intro x y xy eq eq'
  obtain ⟨p,hp,q,hq,_,_,u,rfl,rfl⟩ := arc_sides r.table xy
  obtain rfl := same_index r.range hi hp eq
  obtain rfl := same_index r.range hj hq eq'
  exact congrArg (priorReading A j) (Function.leftInverse_invFun left.bij.1 u)

theorem itinerary_clock (r : Record A m s) (n : ℕ) (a : ℕ → Tick)
    (h : follows r.P n a) : ∃ k : ℝ → ℝ, Clock k ∧
      ∀ b, follows r.P n b → (∀ i ≤ n, sameCopy (a i) (b i)) → k (b 0).1.2 = (b n).1.2 := by
  induction n with
  | zero => exact ⟨_,shift_clock 0,fun b _ _ => add_zero _⟩
  | succ n ih =>
    obtain ⟨g,hg,prev⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨f,hf,next⟩ := step_clock r (h n (Nat.lt_succ_self n))
    refine ⟨_,clock_comp hg hf,?_⟩
    intro b run same
    have before := prev b (fun i hi => run i (Nat.lt_succ_of_lt hi))
      (fun i hi => same i (Nat.le_succ_of_le hi))
    have last := same (n+1) le_rfl
    change f (g (b 0).1.2) = _
    rw [before]
    exact next (b n) (other (b (n+1))) (run n (Nat.lt_succ_self n)) (same n (Nat.le_succ n))
      ⟨last.1,congrArg Bool.not last.2⟩

/-- A fixed returning itinerary has a single increasing piecewise
linear extension, including the case of just one possible start. -/
theorem return_extension (r : Record A m s) (n : ℕ) (a : ℕ → Tick)
    (h : follows r.P n a) (back : sameCopy (a 0) (a n)) :
    ∃ k : ℝ ≃o ℝ, piecewise k ∧
      ∀ b, follows r.P n b → (∀ i ≤ n, sameCopy (a i) (b i)) → k (b 0).1.2 = (b n).1.2 := by
  obtain ⟨k,ck,read⟩ := itinerary_clock r n a h
  have start := read a h (fun _ _ => ⟨rfl,rfl⟩)
  have make (f : ℝ → ℝ) (c : Clock f) (inc : StrictMono f)
      (eq : ∀ b, follows r.P n b → (∀ i ≤ n, sameCopy (a i) (b i)) →
        f (b 0).1.2 = (b n).1.2) : ∃ k : ℝ ≃o ℝ, piecewise k ∧
      ∀ b, follows r.P n b → (∀ i ≤ n, sameCopy (a i) (b i)) → k (b 0).1.2 = (b n).1.2 := by
    obtain ⟨u,e,_,_⟩ := sweep_iso f inc c.bij.2
    have coe : (⇑u : ℝ → ℝ) = f := funext e
    exact ⟨u,by rw [coe]; exact affine_pieces c.cont c.affine,fun _ run same =>
      (e _).trans (eq _ run same)⟩
  rcases ck.mono with inc|dec
  · exact make k ck inc read
  apply make _ (shift_clock ((a n).1.2 - (a 0).1.2)) (fun _ _ lt => add_lt_add_left lt _)
  intro b hb same
  have abb := read b hb same
  have ab := r.returns n a b h hb same back
  have ba := r.returns n b a hb h (fun i hi => ⟨(same i hi).1.symm,(same i hi).2.symm⟩)
    ⟨(same 0 (Nat.zero_le n)).1.symm.trans (back.1.trans (same n le_rfl).1),
      (same 0 (Nat.zero_le n)).2.symm.trans (back.2.trans (same n le_rfl).2)⟩
  rcases lt_trichotomy (a 0).1.2 (b 0).1.2 with lt|eq|gt
  · have bad := dec lt
    rw [start,abb] at bad
    exact (not_lt_of_ge bad.le (ab.mp lt)).elim
  · rw [← eq] at abb ⊢
    rw [start] at abb
    linarith
  · have bad := dec gt
    rw [start,abb] at bad
    exact (not_lt_of_ge bad.le (ba.mp gt)).elim

end Lax610153Proofs
