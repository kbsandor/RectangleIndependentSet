import Lax610153.Orientation

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation

/-- Consecutive edges share a position, so a nonempty walk in a union of
position-disjoint systems belongs to one system throughout. -/
theorem assemble_unmoved_walk {ι : Type} {S : Set ι} {Q : ι → Lax610153.Walks.System}
    (sym : ∀ i ∈ S, ∀ x y, Q i x y → Q i y x)
    (apart : ∀ i ∈ S, ∀ j ∈ S, ∀ x y u v, Q i x y → Q j u v → x.1 = u.1 → i = j)
    {a : ℕ → Tick} {n : ℕ} (pos : 0 < n)
    (go : follows (fun x y => ∃ i ∈ S, Q i x y) n a) :
    ∃ i ∈ S, follows (Q i) n a := by
  obtain ⟨i, hi, start⟩ := go 0 pos
  refine ⟨i, hi, ?_⟩
  intro k
  induction k with
  | zero => exact fun _ => start
  | succ k ih =>
    intro hk
    have edge := ih (Nat.lt_of_succ_lt hk)
    obtain ⟨j, hj, next⟩ := go (k + 1) hk
    have same := apart i hi j hj _ _ _ _ (sym i hi _ _ edge) next rfl
    exact same.symm ▸ next

/-- Position preservation carries the disjointness of the supports through
the transfer. -/
theorem assemble_walk {ι : Type} {S : Set ι} {Q : ι → Lax610153.Walks.System} {F : Lax610153.Walks.System}
    (_mf : Lax610153.Copies.PartialMatching F) (pres : preservesPositions F)
    (sym : ∀ i ∈ S, ∀ x y, Q i x y → Q i y x)
    (apart : ∀ i ∈ S, ∀ j ∈ S, ∀ x y u v, Q i x y → Q j u v → x.1 = u.1 → i = j)
    {a : ℕ → Tick} {n : ℕ} (pos : 0 < n)
    (go : follows (moved F (fun x y => ∃ i ∈ S, Q i x y)) n a) :
    ∃ i ∈ S, follows (moved F (Q i)) n a := by
  refine assemble_unmoved_walk
    (Q := fun i => moved F (Q i)) (a := a) (n := n) (S := S) ?_ ?_ pos ?_
  · intro i hi x y edge
    obtain ⟨u, v, hu, hv, huv⟩ := edge
    exact ⟨v, u, hv, hu, sym i hi u v huv⟩
  · intro i hi j hj x y u v first second same
    obtain ⟨p, q, px, qy, pq⟩ := first
    obtain ⟨r, s, ru, sv, rs⟩ := second
    exact apart i hi j hj p q r s pq rs (pres p x r u px ru same)
  · intro k hk
    obtain ⟨u, v, hu, hv, i, hi, huv⟩ := go k hk
    exact ⟨i, hi, u, v, hu, hv, huv⟩

/-- A union of position-disjoint pairings is itself a pairing. -/
theorem paired_assembly {ι : Type} {S : Set ι} {Q : ι → Lax610153.Walks.System}
    (paired : ∀ i ∈ S, Paired (Q i))
    (apart : ∀ i ∈ S, ∀ j ∈ S, ∀ x y u v, Q i x y → Q j u v → x.1 = u.1 → i = j) :
    Paired (fun x y => ∃ i ∈ S, Q i x y) := by
  have rev (x y : Tick) (h : ∃ i ∈ S, Q i x y) : ∃ i ∈ S, Q i y x := by
    obtain ⟨i, hi, edge⟩ := h
    exact ⟨i, hi, (paired i hi).reverse x y edge⟩
  have unique (x y z : Tick) (h : ∃ i ∈ S, Q i x y) (k : ∃ i ∈ S, Q i x z) : y = z := by
    obtain ⟨i, hi, first⟩ := h
    obtain ⟨j, hj, second⟩ := k
    have same := apart i hi j hj x y x z first second rfl
    exact (paired i hi).matching.1 x y z first (same.symm ▸ second)
  refine ⟨rev, ⟨unique, fun x y z h k => unique x y z (rev y x h) (rev z x k)⟩, ?_⟩
  intro x h
  obtain ⟨i, hi, edge⟩ := h
  exact (paired i hi).different x edge

end Lax610153Proofs
