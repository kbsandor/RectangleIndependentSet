import Lax610153Proofs.LocalRods
import Lax610153Proofs.CutBound

open scoped BigOperators

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Combs Lax610153.Extensions
open Lax610153.Groups Lax610153.Panels Lax610153.Arms Lax610153.Sweeps
open Lax610153.Pieces Lax610153.Provisional Lax610153.Subdivision

/-- A straight segment with relative interior in the local set meets at
most six times the threshold plus endpoint allowance in free segments. -/
theorem inside_free {ι : Type} [DecidableEq ι] {S : ι → Segment} {q : State ι}
    {g : Rules ι} {d : ℕ} {B : Cell} {N : Layout B} {K : Set Cell} {P : Region}
    (h : Recorded S B q N.D) (hd : 0 < d) (stop : Stopped S B g d q)
    (hk : K ∈ N.U) (sub : P ⊆ interior (area K))
    (one : ∀ w ∈ carried N.M N.E K, ∀ x, AtBase N.M w.tip.rod x →
      (arm w.tip x ∩ P).Nonempty → ∀ v ∈ carried N.M N.E K, ∀ y, AtBase N.M v.tip.rod y →
      (arm v.tip y ∩ P).Nonempty → w = v)
    (s : Segment) (cover : ∀ x ∈ Set.Ioo s.lo s.hi, along s x ∈ P) :
    (contacts S q.free s).card ≤ 6 * (d + 2) := by
  obtain ⟨R, finite, subR, count, rods⟩ := local_rods hk sub one
  have covered : ∀ p ∈ drawing N.D ∩ points s,
      p = along s s.lo ∨ p = along s s.hi ∨ p ∈ drawing R := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := on_rod hp.2
    rcases eq_or_lt_of_le hx.1 with eq | left
    · exact Or.inl (congrArg (along s) eq.symm)
    rcases eq_or_lt_of_le hx.2 with eq | right
    · exact Or.inr (Or.inl (congrArg (along s) eq))
    exact Or.inr (Or.inr (rods ⟨hp.1, cover x ⟨left, right⟩⟩))
  have comp := cut_components s finite subR covered
  rw [h.exactUnion] at comp
  exact (after_threshold_components h.valid hd stop s comp).trans
    (Nat.mul_le_mul_right (d + 2) (by omega))

/-- The free contact bound for a local cut covered by at most two straight pieces. -/
theorem inside_cut {ι : Type} [DecidableEq ι] {S : ι → Segment} {q : State ι}
    {g : Rules ι} {d : ℕ} {B : Cell} {N : Layout B} {K : Set Cell} {P : Region}
    (h : Recorded S B q N.D) (hd : 0 < d) (stop : Stopped S B g d q)
    (hk : K ∈ N.U) (sub : P ⊆ interior (area K))
    (one : ∀ w ∈ carried N.M N.E K, ∀ x, AtBase N.M w.tip.rod x →
      (arm w.tip x ∩ P).Nonempty → ∀ v ∈ carried N.M N.E K, ∀ y, AtBase N.M v.tip.rod y →
      (arm v.tip y ∩ P).Nonempty → w = v)
    (hasCover : small P) : CutBound S q.free d P := by
  obtain ⟨G, count, covers⟩ := hasCover
  have each (s : Segment) (hs : s ∈ G) : (contacts S q.free s).card ≤ 6 * (d + 2) :=
    inside_free h hd stop hk sub one s (covers.2 s hs)
  refine ⟨G, count, covers, ?_⟩
  calc
    _ ≤ ∑ _s ∈ G, 6 * (d + 2) := Finset.sum_le_sum each
    _ = G.card * (6 * (d + 2)) := Finset.sum_const_nat (fun _ _ => rfl)
    _ ≤ 2 * (6 * (d + 2)) := Nat.mul_le_mul_right _ count
    _ = 12 * (d + 2) := by rw [← Nat.mul_assoc]

end Lax610153Proofs
