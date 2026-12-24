import Lax610153.Provisional
import Lax610153Proofs.CutCover
import Lax610153Proofs.CutRods

open scoped BigOperators

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.Spines
open Lax610153.Extensions Lax610153.Atlas Lax610153.Groups Lax610153.Mixed
open Lax610153.PanelLemma Lax610153.Pieces Lax610153.Copies Lax610153.Transfer
open Lax610153.Combs Lax610153.Provisional

variable {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
variable {L : Cell → Labels} {C : Set Cell}

theorem moving_free_bound {ι : Type} [DecidableEq ι] {S : ι → Segment} {q : State ι}
    {g : Rules ι} {d : ℕ} {U : Set (Set Cell)} {P : Set Cell → Set Rod}
    {times : Set Cell → Stroke → ℝ} {read : Entry → ℝ → ℝ} {cuts : Set Cell → ℝ → Region}
    (h : Recorded S B q D) (hd : 0 < d) (stop : Stopped S B g d q)
    (c : Plan B D M E F L) (til : PanelTiling B D M E F U P)
    (timed : Timed M E U P times read cuts) (hc : C ∈ U) (t : ℝ) :
    CutBound S q.free d (cuts C t) := by
  obtain ⟨G, count, covers⟩ := timed.pieces C hc t
  obtain ⟨K, finiteK, subK, countK, rods⟩ := cut_rods c til hc (timed.schedule C hc) t
  have each (s : Segment) (hs : s ∈ G) : (contacts S q.free s).card ≤ 6 * (d + 2) := by
    have covered : ∀ p ∈ drawing D ∩ points s,
        p = along s s.lo ∨ p = along s s.hi ∨ p ∈ drawing K := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := on_rod hp.2
      rcases eq_or_lt_of_le hx.1 with eq | left
      · exact Or.inl (congrArg (along s) eq.symm)
      rcases eq_or_lt_of_le hx.2 with eq | right
      · exact Or.inr (Or.inl (congrArg (along s) eq))
      exact Or.inr (Or.inr (rods ⟨hp.1, covers.2 s hs x ⟨left, right⟩⟩))
    have comp := cut_components s finiteK subK covered
    rw [h.exactUnion] at comp
    exact (after_threshold_components h.valid hd stop s comp).trans
      (Nat.mul_le_mul_right (d + 2) (by omega))
  refine ⟨G, count, covers, ?_⟩
  calc
    _ ≤ ∑ _s ∈ G, 6 * (d + 2) := Finset.sum_le_sum each
    _ = G.card * (6 * (d + 2)) := Finset.sum_const_nat (fun _ _ => rfl)
    _ ≤ 2 * (6 * (d + 2)) := Nat.mul_le_mul_right _ count
    _ = 12 * (d + 2) := by rw [← Nat.mul_assoc]

end Lax610153Proofs
