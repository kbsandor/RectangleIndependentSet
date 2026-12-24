import Lax610153Proofs.FreshEvents
import Lax610153Proofs.InsertionLoss
import Lax610153.WindowTests
import Lax610153.StripFamily

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Groups Lax610153.Ranking Lax610153.Spines
open Lax610153.Extensions Lax610153.Copies Lax610153.Predecessor
open Lax610153.Ports Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Update Lax610153.Subdivision Lax610153.Transfer Lax610153.Combs
open Lax610153.WindowTests Lax610153.Deletions
open Lax610153.StripFamily
open scoped BigOperators Classical

/-- Aggregate the new local construction's losses over the versions.
Only the two endpoint omissions are charged outside the local budget. -/
theorem mate_actual_losses {ι : Type} [DecidableEq ι]
    {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {S : ι → Segment} {q t : State ι} {d m s : ℕ}
    {H : Entry → Set ℝ} {J L : Entry × Entry → Set ℝ}
    (hm : 0 < m) (prev : Recorded S B q A.D)
    (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M)
    (teeth : Rod.bar '' (T.D \ T.M) =
      Rod.bar '' (A.D \ A.M) ∪ S '' ((q.free : Set ι) \ (t.free : Set ι)))
    (step : GeometricStep S t d G T H J L) (R : Ranges) (winner : Tick → Fin m)
    (Good : Fin m → Layer s → Prop)
    (construct : ∀ v (V : Finset Rod) (a b : Rod → Tick),
      V.card ≤ (q.free \ t.free).card →
      (∀ i ∈ V, newly (fresh G H L R) winner v (a i) (b i)) →
      ∃ M : Layer s, Good v M ∧
        ∃ bad : Finset Rod, bad ⊆ V ∧ m*bad.card ≤ 2*(q.free \ t.free).card ∧
          ∀ i ∈ V, i ∉ bad → protectedPairs M (a i) (b i)) :
    ∃ M : Fin m → Layer s, (∀ v, Good v (M v)) ∧
      (∀ v, (losses A T R (fun i => protectedPairs (M i)) v).Finite) ∧
      (∑ v, (losses A T R (fun i => protectedPairs (M i)) v).ncard) ≤
        4*(q.free \ t.free).card := by
  classical
  obtain ⟨fin,count⟩ := assigned_count keep teeth
  change (eligible A T).Finite at fin
  obtain ⟨left,right,actual⟩ := fix_events (eligible_event prev keep marks teeth step R)
  let W := fin.toFinset
  let omitted (v : Fin m) := W.filter (fun i =>
    winner (other (left i)) = v ∨ winner (other (right i)) = v)
  let present (v : Fin m) := W.filter (fun i =>
    winner (other (left i)) ≠ v ∧ winner (other (right i)) ≠ v)
  have upper : W.card ≤ (q.free \ t.free).card := by
    rw [← Set.ncard_coe_finset,show (↑W : Set Rod) = eligible A T from fin.coe_toFinset]
    exact count
  have added (v : Fin m) (i : Rod) (hi : i ∈ present v) :
      newly (fresh G H L R) winner v (left i) (right i) := by
    obtain ⟨inW,leftKeeps,rightKeeps⟩ := Finset.mem_filter.mp hi
    exact Or.inl ⟨(actual i (fin.mem_toFinset.mp inW)).1,leftKeeps,rightKeeps⟩
  have each (v : Fin m) := construct v (present v) left right
    ((Finset.card_filter_le _ _).trans upper) (added v)
  choose M good bad _small price retained using each
  refine ⟨M,good,fun v => fin.subset (fun _ h => h.1),?_⟩
  have bounded (v : Fin m) :
      (losses A T R (fun i => protectedPairs (M i)) v).ncard ≤ (omitted v).card+(bad v).card := by
    have sub : losses A T R (fun i => protectedPairs (M i)) v ⊆
        (↑(omitted v ∪ bad v) : Set Rod) := by
      intro i hi
      obtain ⟨eligibleI,absent⟩ := hi
      have inW : i ∈ W := fin.mem_toFinset.mpr eligibleI
      change i ∈ omitted v ∪ bad v
      by_cases missing : winner (other (left i)) = v ∨ winner (other (right i)) = v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inW,missing⟩)
      · apply Finset.mem_union_right
        by_contra ok
        have inP : i ∈ present v := Finset.mem_filter.mpr ⟨inW,
          fun e => missing (Or.inl e),fun e => missing (Or.inr e)⟩
        exact absent ((actual i eligibleI).2 _ (retained v i inP ok))
    exact (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans
      ((Set.ncard_coe_finset _).le.trans (Finset.card_union_le _ _))
  have omissions : (∑ v, (omitted v).card) ≤ 2*(q.free \ t.free).card :=
    (insertion_loss W (fun i => winner (other (left i)))
      (fun i => winner (other (right i)))).trans (Nat.mul_le_mul_left 2 upper)
  have localLoss : (∑ v, (bad v).card) ≤ 2*(q.free \ t.free).card := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _v : Fin m, 2*(q.free \ t.free).card := Finset.sum_le_sum (fun v _ => price v)
      _ = _ := by simp
  calc
    _ ≤ ∑ v, ((omitted v).card+(bad v).card) := Finset.sum_le_sum (fun v _ => bounded v)
    _ = (∑ v, (omitted v).card) + (∑ v, (bad v).card) := Finset.sum_add_distrib
    _ ≤ _ := (Nat.add_le_add omissions localLoss).trans (by omega)

end Lax610153Proofs
