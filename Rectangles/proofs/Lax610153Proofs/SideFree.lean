import Lax610153Proofs.LineInterval
import Lax610153Proofs.LineSplit
import Lax610153Proofs.InsideFree

open scoped BigOperators

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Combs Lax610153.Extensions
open Lax610153.Groups Lax610153.Panels Lax610153.Arms Lax610153.Sweeps Lax610153.Subdivision

/-- A straight side in a panel that avoids the supported arms has at most
three pieces, each with at most six times the contact allowance. -/
theorem side_free {ι : Type} [DecidableEq ι] {S : ι → Segment} {q : State ι}
    {g : Rules ι} {d : ℕ} {B : Cell} {N : Layout B} {K : Set Cell}
    (h : Recorded S B q N.D) (hd : 0 < d) (stop : Stopped S B g d q)
    (hk : K ∈ N.U) (s : Segment) (sub : points s ⊆ area K)
    (away : ∀ w ∈ carried N.M N.E K, ∀ x, AtBase N.M w.tip.rod x →
      Disjoint (arm w.tip x) (points s)) :
    (contacts S q.free s).card ≤ 18 * (d + 2) := by
  classical
  have connected := line_interval (N.valid K hk) s
  rw [N.region K hk] at connected
  obtain ⟨G, count, cover, kinds⟩ := line_split s (area K) sub connected
  have each (t : Segment) (ht : t ∈ G) : (contacts S q.free t).card ≤ 6 * (d + 2) := by
    obtain ⟨ts, inner | outer⟩ := kinds t ht
    · let P := points s ∩ interior (area K)
      refine inside_free h hd stop hk (P := P) Set.inter_subset_right ?_ t ?_
      · intro w hw x bx meet v hv y by' meet'
        obtain ⟨p, armPoint, pointOnSide, _⟩ := meet
        exact (Set.disjoint_left.mp (away w hw x bx) armPoint pointOnSide).elim
      · intro x hx
        exact ⟨ts (along_mem.mpr (Set.Ioo_subset_Icc_self hx)), inner x hx⟩
    · exact (wall_free_bound h hd stop N.plan.done.1 t
        (outer.trans (N.til.tiling.boundary K hk))).trans
        (Nat.mul_le_mul_right (d + 2) (by decide : 4 ≤ 6))
  have contactCover : contacts S q.free s ⊆ G.biUnion (contacts S q.free) := by
    intro i hi
    obtain ⟨free, p, hs, hp⟩ := Finset.mem_filter.mp hi
    obtain ⟨t, ht, hpt⟩ := cover p hs
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨free, p, hpt, hp⟩⟩
  calc
    (contacts S q.free s).card ≤ (G.biUnion (contacts S q.free)).card :=
      Finset.card_le_card contactCover
    _ ≤ ∑ t ∈ G, (contacts S q.free t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ G, 6 * (d + 2) := Finset.sum_le_sum each
    _ = G.card * (6 * (d + 2)) := Finset.sum_const_nat (fun _ _ => rfl)
    _ ≤ 3 * (6 * (d + 2)) := Nat.mul_le_mul_right _ count
    _ = 18 * (d + 2) := by rw [← Nat.mul_assoc]

end Lax610153Proofs
