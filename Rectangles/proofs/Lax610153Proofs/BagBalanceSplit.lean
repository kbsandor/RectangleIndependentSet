import Lax610153Proofs.SeparatorGroups
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

namespace Lax610153Proofs

open Finset
open scoped Classical

/-- Combine components of size at most half the selected family into
two sides, each of size at most two thirds of that family. -/
theorem balanced_cut_of_half {α : Type} [DecidableEq α]
    {G : SimpleGraph α} {C : ℝ} {V D : Finset α}
    (sub : D ⊆ V) (cost : (D.card : ℝ) ≤ C * √(V.card : ℝ))
    (bound : ∀ x, x ∈ V \ D → 2 * ((V \ D).filter (fun y => Relation.ReflTransGen
      (fun u v => u ∈ V \ D ∧ v ∈ V \ D ∧ G.Adj u v) x y)).card ≤ V.card) :
    Nonempty (BalancedCut G C V) := by
  classical
  let survivors := V \ D
  let Step (u v : α) := u ∈ survivors ∧ v ∈ survivors ∧ G.Adj u v
  let Closed (U : Finset α) :=
    ∀ ⦃x y⦄, x ∈ U → y ∈ survivors → G.Adj x y → y ∈ U
  let choices := survivors.powerset.filter fun U => 3 * U.card ≤ 2 * V.card ∧ Closed U
  have candidate {U : Finset α} :
      U ∈ choices ↔ U ⊆ survivors ∧ 3 * U.card ≤ 2 * V.card ∧ Closed U := by
    simp [choices, mem_powerset]
  have someChoice : choices.Nonempty := ⟨∅, candidate.mpr (by simp [Closed])⟩
  obtain ⟨left, valid, maximal⟩ := exists_max_image choices Finset.card someChoice
  obtain ⟨leftSub, leftSmall, leftClosed⟩ := candidate.mp valid
  let right := survivors \ left
  have split : left ∪ right = survivors := by
    rw [union_comm]
    exact sdiff_union_of_subset leftSub
  have disjointSides : Disjoint left right := sdiff_disjoint.symm
  have rightSub : right ⊆ survivors := sdiff_subset
  have rightSmall : 3 * right.card ≤ 2 * V.card := by
    by_contra! rightLarge
    have sum : left.card + right.card ≤ V.card := by
      rw [← card_union_of_disjoint disjointSides, split]
      exact card_le_card sdiff_subset
    have leftThird : 3 * left.card < V.card := by omega
    have rightPos : 0 < right.card := by omega
    obtain ⟨x, hx⟩ := card_pos.mp rightPos
    let comp := survivors.filter fun y => Relation.ReflTransGen Step x y
    have xComp : x ∈ comp := mem_filter.mpr ⟨rightSub hx, Relation.ReflTransGen.refl⟩
    have compSub : comp ⊆ survivors := filter_subset _ _
    have compClosed : Closed comp := by
      intro u v hu hv adj
      obtain ⟨uSurv, walk⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hv, walk.tail ⟨uSurv, hv, adj⟩⟩
    have half : 2 * comp.card ≤ V.card := bound x (rightSub hx)
    have compSmall : 3 * comp.card ≤ 2 * V.card := by omega
    have compLe := maximal comp (candidate.mpr ⟨compSub, compSmall, compClosed⟩)
    have noLeft {y : α} (path : Relation.ReflTransGen Step x y) : y ∉ left := by
      induction path with
      | refl => exact (mem_sdiff.mp hx).2
      | @tail u v _ step ih =>
        intro hit
        exact ih (leftClosed hit step.1 step.2.2.symm)
    have disjointComp : Disjoint left comp :=
      disjoint_left.mpr fun _ hy hc => noLeft (mem_filter.mp hc).2 hy
    have comboSmall : 3 * (left ∪ comp).card ≤ 2 * V.card := by
      rw [card_union_of_disjoint disjointComp]
      omega
    have comboClosed : Closed (left ∪ comp) := by
      intro u v hu hv adj
      rcases mem_union.mp hu with hl | hc
      · exact mem_union_left _ (leftClosed hl hv adj)
      · exact mem_union_right _ (compClosed hc hv adj)
    have comboLe := maximal (left ∪ comp)
      (candidate.mpr ⟨union_subset leftSub compSub, comboSmall, comboClosed⟩)
    rw [card_union_of_disjoint disjointComp] at comboLe
    have compPos := card_pos.mpr ⟨x, xComp⟩
    omega
  refine ⟨{
    removed := D
    left := left
    right := right
    cover := ?_
    removedLeft := disjoint_left.mpr (fun _ hd hl => (mem_sdiff.mp (leftSub hl)).2 hd)
    removedRight := disjoint_left.mpr (fun _ hd hr => (mem_sdiff.mp (rightSub hr)).2 hd)
    sides := disjointSides
    leftSmall := leftSmall
    rightSmall := rightSmall
    cost := cost
    noCross := by
      intro _ _ hx hy adj
      exact (mem_sdiff.mp hy).2 (leftClosed hx (rightSub hy) adj) }⟩
  rw [union_assoc, split, union_comm]
  exact sdiff_union_of_subset sub

end Lax610153Proofs
