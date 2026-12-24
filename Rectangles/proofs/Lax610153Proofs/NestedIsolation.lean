import Lax610153.SegmentTrees
import Lax610153Proofs.SlabTree
import Lax610153Proofs.CornerSupport

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Spines
open Lax610153.SweepCharges Lax610153.SegmentTrees

private theorem peeling_corner_width {U W : Finset Region} {P : Region} {w : ℕ}
    (tree : SlabPeeling U P W) (hostPrice : sides P ≤ w)
    (cutPrice : ∀ R ∈ U, sides R ≤ w) : SlabPeeling.Bounded U (w+1) tree := by
  have one : 1 ≤ w + 1 := by omega
  have square : w + 1 ≤ (w + 1)^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right one (show 1 ≤ 2 by decide)
  have wSquare : w ≤ (w+1)^2 := (Nat.le_add_right w 1).trans square
  induction tree with
  | leaf P host =>
    exact SlabPeeling.Bounded.leaf (host := host) (hostPrice.trans (wSquare.trans (by
      simpa only [Nat.one_mul] using
        Nat.mul_le_mul_right ((w+1)^2) (show 1 ≤ 128 by decide))))
  | @split P R W cut host part sub next ih =>
    have rPrice := cutPrice R cut
    have remainder : sides (closure (P \ R)) ≤ 8*(w+1)^2 := by
      calc
        _ ≤ 2*(sides P + sides R)^2 := slab_sides host part
        _ ≤ 2*(2*(w+1))^2 := Nat.mul_le_mul_left 2
          (Nat.pow_le_pow_left ((Nat.add_le_add hostPrice rPrice).trans (by omega)) 2)
        _ = _ := by ring
    have combined : sides P + sides R + sides (closure (P \ R)) ≤ 192*(w+1)^2 := by
      calc
        _ ≤ (w+1)^2 + (w+1)^2 + 8*(w+1)^2 :=
          Nat.add_le_add (Nat.add_le_add (hostPrice.trans wSquare) (rPrice.trans wSquare)) remainder
        _ = 10*(w+1)^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
    exact SlabPeeling.Bounded.split (cut := cut) (host := host) (part := part) (sub := sub)
      combined (remainder.trans (Nat.mul_le_mul_right _ (by decide))) (ih rPrice)

/-- At each cut a strict segment either descends into the cut or lies
wholly in the open remainder. -/
private theorem peeling_contains_segment {U W : Finset Region} {P : Region} {e : Segment}
    (tree : SlabPeeling U P W) (inside : points e ⊆ interior P)
    (strict : ∀ R ∈ U, respects e R) :
    ∃ T ∈ W, points e ⊆ interior T := by
  induction tree with
  | leaf P _ => exact ⟨P, Finset.mem_singleton_self _, inside⟩
  | @split P R W cut host part sub next ih =>
    rcases strict R cut with entered | missed
    · obtain ⟨T, hT, contained⟩ := ih entered
      exact ⟨T, Finset.mem_insert_of_mem hT, contained⟩
    · refine ⟨closure (P \ R), Finset.mem_insert_self _ _, fun p hp => ?_⟩
      have openPart : IsOpen (interior P ∩ Rᶜ) :=
        isOpen_interior.inter (region_isClosed part).isOpen_compl
      have included : interior P ∩ Rᶜ ⊆ closure (P \ R) :=
        fun _ h => subset_closure ⟨interior_subset h.1, h.2⟩
      exact interior_maximal included openPart ⟨inside hp, Set.disjoint_left.mp missed hp⟩

/-- Nested cuts with strict side tests and pairwise separation give a
binary isolation tree. Its width depends on the largest cut complexity
and is independent of the number of cuts. -/
theorem nested_isolation {ι : Type} {S : ι → Segment} {V : Finset ι} {P : Region}
    (reg : IsRegion P) {w : ℕ} (price : sides P ≤ w)
    (inside : ∀ i ∈ V, points (S i) ⊆ interior P) (U : Finset Region)
    (cuts : ∀ R ∈ U, IsRegion R ∧ R ⊆ P ∧ sides R ≤ w)
    (nested : ∀ R ∈ U, ∀ Q ∈ U, R ⊆ Q ∨ Q ⊆ R)
    (strict : ∀ i ∈ V, ∀ R ∈ U, respects (S i) R)
    (split : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → ∃ R ∈ U,
      ¬(points (S i) ⊆ interior R ↔ points (S j) ⊆ interior R)) :
    isolates S V P (192*(w+1)^2) := by
  classical
  obtain ⟨W, _, _, _, _, position, tree⟩ := slab_chain_peeling U reg
    (fun R hR => (cuts R hR).1) (fun R hR => (cuts R hR).2.1) nested
  have width := peeling_corner_width tree price (fun R hR => (cuts R hR).2.2)
  have placed (i : ι) (hi : i ∈ V) : ∃ T ∈ W, points (S i) ⊆ interior T :=
    peeling_contains_segment tree (inside i hi) (strict i hi)
  choose! leaf member contained using placed
  refine ⟨W, leaf, slab_tree width, ?_, fun i hi => ⟨member i hi, contained i hi⟩⟩
  intro i hi j hj same
  by_contra ne
  obtain ⟨R, hR, separates⟩ := split i hi j hj ne
  have atI := contained i hi
  have atJ : points (S j) ⊆ interior (leaf i) := same.symm ▸ contained j hj
  rcases position (leaf i) (member i hi) R hR with enters | avoids
  · exact separates (iff_of_true (atI.trans enters) (atJ.trans enters))
  · have no {e : Segment} (fits : points e ⊆ interior (leaf i)) :
        ¬ points e ⊆ interior R := by
      intro sub
      obtain ⟨x, hx⟩ := segment_nonempty e
      exact Set.disjoint_left.mp avoids (fits hx) (interior_subset (sub hx))
    exact separates (iff_of_false (no atI) (no atJ))

end Lax610153Proofs
