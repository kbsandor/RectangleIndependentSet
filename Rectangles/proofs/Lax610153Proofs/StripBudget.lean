import Lax610153Proofs.OverlaySchedule
import Lax610153Proofs.AllSlabs

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.TimeRanges Lax610153.Bands Lax610153.StripFamily Lax610153.CyclicStrip
open Lax610153.Strips Lax610153.StripSchedule Lax610153.RowAccounting
open Lax610153.BandRegions Lax610153.StripPrefixes Lax610153.PrefixOrder
open Lax610153.Versions (Record base)
open Lax610153.WholeStrips
open scoped Classical
variable {B : Cell} {A : Source B} {m s n : ℕ} {r : Record A m s} {X : Sheet m s}
variable {v : Fin m} {i : Index s} {f g : Tick → Prop}

open Lax610153.Spines Lax610153.Extensions Lax610153.Required Lax610153.Sweeps
open Lax610153.Panels Lax610153.SweepCharges Lax610153.Levels Lax610153.Combs
variable {ι : Type} {S : ι → Segment} {V : Finset ι} {d : ℕ} {cuts : Index s → Finset ℝ}
open Lax610153.Slabs
variable {M : Finset Point} {G : ℕ} {L : Index s → Finset Region}
open Lax610153.Overlay Lax610153.SegmentTrees Lax610153.Schedules
variable {k l : Level S B m s} {Y : Sheet m s} {H : Memory}

variable {visits : List (Level S B m s × Sheet m s)} {ds : List ℕ} {stages : List (Stage ι s)}
variable {F : Finset Segment}

/-- Costs are indexed by the threshold where the cut was actually made.
The last visit charges whole strips only. -/
noncomputable def stripBudget : List (Level S B m s × Sheet m s) → List ℕ → List (Stage ι s) → ℕ
  | [(a,U)], [t], [] => (2+168*(t+2))*Q a.book U
  | (a,U)::tail, t::ts, D::rest =>
      (2+168*(t+2))*scaleCost a U D + stripBudget tail ts rest
  | _, _, _ => 0

noncomputable def cutBudget : List (Level S B m s × Sheet m s) → List ℕ → List (Stage ι s) → ℕ
  | (a,U)::tail, t::ts, D::rest =>
      (2+168*(t+2))*scaleCost a U D + cutBudget tail ts rest
  | _, _, _ => 0

private theorem cost_of_pair {J : Finset Rod} {R : Finset ι} {b : ℕ}
    (n : J.card ≤ 2*b) (m : R.card ≤ 168*(d+2)*b) :
    (J.image Rod.bar ∪ R.image S).card ≤ (2+168*(d+2))*b := by
  rw [Nat.add_mul]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans n) (Finset.card_image_le.trans m))

theorem charge_stages (p : Partitions F v G H visits ds stages) :
    ∃ R : Finset Segment, R.card ≤ cutBudget visits ds stages ∧
      ∀ e ∉ R, ∀ w ∈ stages, e ∉ Rod.bar '' (w.exceptions : Set Rod) ∧ e ∉ S '' (w.free : Set ι) := by
  induction p with
  | last => exact ⟨∅,by simp,by simp⟩
  | @more H a b U V t ts D tail rest here _ ih =>
    obtain ⟨R,size,good⟩ := ih
    let localCost := D.exceptions.image Rod.bar ∪ D.free.image S
    refine ⟨localCost ∪ R,?_,?_⟩
    · rw [cutBudget]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add (cost_of_pair here.losses.assigned here.losses.crossing) size)
    intro e out w hw
    rcases List.mem_cons.mp hw with rfl | mem
    · have no : e ∉ localCost := fun yes => out (Finset.mem_union_left _ yes)
      simpa only [localCost,Finset.mem_union,Finset.mem_image,not_or,Set.mem_image,Finset.mem_coe]
        using no
    · exact good e (fun m => out (Finset.mem_union_right _ m)) w mem

theorem final_strips (hs : 0 < s) (h : presents k.book X)
    (price : limits S k.q.free k.A d) (v : Fin m) :
    ∃ R : Finset Segment, R.card ≤ (2+168*(d+2))*Q k.book X ∧
      ∀ e ∉ R, ((∃ b ∈ k.q.free, S b = e) ∨
        ∃ j ∈ k.A.D \ k.A.M, j.bar = e ∧ protectedAt k.book X v j) →
        ∃ i ∈ members X v, points e ⊆ interior (zone k.A i) := by
  obtain ⟨J,R,num,_,limit,assigned,free⟩ :=
    strip_losses hs h v price k.recorded.valid.input (fun _ => ∅)
  simp only [cutCount, Finset.card_empty,Finset.sum_const_zero,Nat.mul_zero,Nat.add_zero] at num limit
  refine ⟨_,cost_of_pair (S := S) num limit,?_⟩
  intro e out present
  rcases present with ⟨b,hb,rfl⟩ | ⟨j,_,rfl,rep⟩
  · obtain ⟨i,hi,good,_⟩ := free b hb (fun mem =>
      out (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem)))
    exact ⟨i,hi,good.1⟩
  obtain ⟨i,hi,good⟩ := assigned j (fun mem =>
    out (Finset.mem_union_left _ (Finset.mem_image_of_mem _ mem))) rep
  exact ⟨i,hi,good.1⟩

variable {α : Type} [DecidableEq ι] [LinearOrder α]
variable {g : Rules ι} {policy : Policy S B m s α} {total : ℕ}

theorem terminal_budget (hist : TrailHistory g policy k X ds l Y total visits)
    (p : Partitions F v G H visits (d::ds) stages) :
    ∃ t, (d::ds).getLast? = some t ∧ limits S l.q.free l.A t ∧
      cutBudget visits (d::ds) stages + (2+168*(t+2))*Q l.book Y =
        stripBudget visits (d::ds) stages := by
  induction hist generalizing H d stages with
  | nil =>
    cases p with
    | last price => exact ⟨d,rfl,price,by simp [cutBudget,stripBudget]⟩
  | @cons a b c U V W e n es tail _ _ _ rest ih =>
    obtain ⟨more,eq⟩ := history_head rest
    subst tail
    cases p with
    | more _ later =>
      obtain ⟨t,last,price,cost⟩ := ih later
      exact ⟨t,by simpa using last,price,by rw [cutBudget,stripBudget,Nat.add_assoc,cost]⟩

end Lax610153Proofs
