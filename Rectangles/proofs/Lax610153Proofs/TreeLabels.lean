import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card

/-!
# Rooted tree path labels
-/

namespace Lax610153Proofs

open SimpleGraph

private noncomputable def ancestorLabels {α : Type} [DecidableEq α] (root : α)
    (parent : α → α) (level : α → ℕ)
    (decrease : ∀ x, x ≠ root → level (parent x) < level x) (x : α) : Finset α :=
  if _h : x = root then {root}
  else insert x (ancestorLabels root parent level decrease (parent x))
termination_by level x
decreasing_by exact decrease x _h

/-- Root the tree at the given vertex. A vertex inherits all labels of
its parent and contributes at most one label of its own. -/
theorem tree_labels {α : Type} [Finite α] (D : SimpleGraph α) (root : α) (d : ℕ)
    (tree : D.IsTree) (depth : ∀ x, ∃ p : D.Walk root x, p.IsPath ∧ p.length ≤ d) :
    ∃ (parent : α → α) (level : α → ℕ) (labels : α → Finset α),
      (∀ x, x ≠ root → D.Adj (parent x) x ∧ level (parent x) < level x ∧
        labels (parent x) ⊆ labels x) ∧
      (∀ x, x ∈ labels x ∧ (labels x).card ≤ d + 1) ∧
      (∀ x z, z ∈ labels x → z ≠ x → x ≠ root ∧ z ∈ labels (parent x)) := by
  classical
  let level (x : α) := D.dist x root
  have closer (x : α) (ne : x ≠ root) :
      ∃ y, D.Adj y x ∧ level y < level x := by
    obtain ⟨p, shortest⟩ := tree.connected.exists_walk_length_eq_dist x root
    cases p with
    | nil => exact (ne rfl).elim
    | cons edge tail =>
      refine ⟨_, edge.symm, (D.dist_le tail).trans_lt ?_⟩
      change tail.length < D.dist x root
      rw [← shortest, Walk.length_cons]
      exact Nat.lt_succ_self _
  let parent (x : α) :=
    if h : x = root then root else Classical.choose (closer x h)
  have selects (x : α) (h : x ≠ root) :
      D.Adj (parent x) x ∧ level (parent x) < level x := by
    simpa only [parent, dif_neg h] using Classical.choose_spec (closer x h)
  let labels := ancestorLabels root parent level (fun x h => (selects x h).2)
  have labelStep (x : α) (h : x ≠ root) : labels x = insert x (labels (parent x)) := by
    unfold labels
    rw [ancestorLabels, dif_neg h]
  have labelRoot : labels root = {root} := by
    unfold labels
    rw [ancestorLabels, dif_pos rfl]
  have card (x : α) : (labels x).card ≤ level x + 1 := by
    induction x using (measure level).wf.induction with
    | h x ih =>
      by_cases eq : x = root
      · subst x
        simp [labelRoot, level]
      · rw [labelStep x eq]
        have previous : (labels (parent x)).card ≤ level (parent x) + 1 :=
          ih (parent x) (selects x eq).2
        have shorter := (selects x eq).2
        exact (Finset.card_insert_le _ _).trans (by omega)
  refine ⟨parent, level, labels, ?_, ?_, ?_⟩
  · intro x h
    exact ⟨(selects x h).1, (selects x h).2,
      (labelStep x h).symm ▸ Finset.subset_insert _ _⟩
  · intro x
    have mem : x ∈ labels x := by
      by_cases h : x = root
      · subst x
        rw [labelRoot]
        exact Finset.mem_singleton_self _
      · rw [labelStep x h]
        exact Finset.mem_insert_self _ _
    obtain ⟨p, _, bound⟩ := depth x
    have distBound : level x ≤ d := (D.dist_le p.reverse).trans (by simpa using bound)
    exact ⟨mem, (card x).trans (Nat.add_le_add_right distBound 1)⟩

  · intro x z member ne
    have notRoot : x ≠ root := by
      rintro rfl
      exact ne (Finset.mem_singleton.mp (labelRoot ▸ member))
    rw [labelStep x notRoot] at member
    exact ⟨notRoot, (Finset.mem_insert.mp member).resolve_left ne⟩

end Lax610153Proofs
