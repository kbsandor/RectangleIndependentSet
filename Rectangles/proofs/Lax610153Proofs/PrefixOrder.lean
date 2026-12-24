import Lax610153.PrefixOrder
import Lax610153Proofs.ReturnBlocks

namespace Lax610153Proofs
open Lax610153.CyclicStrip Lax610153.PrefixOrder

variable {s : ℕ} {C : Cycle s}

private theorem cluster_refl (C : Cycle s) (x : ℝ) : x ∈ cluster C x :=
  (block_partition_at (h := C.h) (n := C.num) C.shift x).1

private theorem cluster_eq {x y : ℝ} (h : y ∈ cluster C x) : cluster C x = cluster C y :=
  (block_partition_at (h := C.h) (n := C.num) C.shift x).2 y h

private theorem cluster_interval (reg : Regular C) (z : ℝ) : (cluster C z).OrdConnected :=
  block_interval reg.numbering (Nat.zero_lt_of_lt C.shift.isLt) C.shift z

private theorem below_cluster (reg : Regular C) {x y z : ℝ}
    (lt : x < z) (outside : x ∉ cluster C z) (member : y ∈ cluster C z) : x < y := by
  apply lt_of_not_ge
  intro yx
  exact outside ((cluster_interval reg z).out member (cluster_refl C z) ⟨yx, lt.le⟩)

private theorem above_cluster (reg : Regular C) {x y z : ℝ}
    (lt : z < x) (outside : x ∉ cluster C z) (member : y ∈ cluster C z) : y < x := by
  apply lt_of_not_ge
  intro xy
  exact outside ((cluster_interval reg z).out (cluster_refl C z) member ⟨lt.le, xy⟩)

/-- Each parameter is in its own prefix. -/
theorem upto_refl (_reg : Regular C) (x : ℝ) : x ∈ upto C x :=
  Or.inr ⟨cluster_refl C x, le_rfl⟩

/-- Prefixes in one block are ordered by anchor, and prefixes in different
blocks are ordered by their geometric position. -/
theorem upto_nested (reg : Regular C) (x y : ℝ) : upto C x ⊆ upto C y ∨ upto C y ⊆ upto C x := by
  have sameBlock {a b : ℝ} (same : cluster C a = cluster C b)
      (order : anchor C a ≤ anchor C b) : upto C a ⊆ upto C b := by
    rintro u (⟨old, outside⟩ | ⟨member, below⟩)
    · exact Or.inl ⟨below_cluster reg old outside (same.symm ▸ cluster_refl C b), same ▸ outside⟩
    · exact Or.inr ⟨same ▸ member, below.trans order⟩
  have ordered {a b : ℝ} (diff : cluster C a ≠ cluster C b) (ab : a < b) :
      upto C a ⊆ upto C b := by
    have aOutside : a ∉ cluster C b := fun member => diff (cluster_eq member).symm
    have bOutside : b ∉ cluster C a := fun member => diff (cluster_eq member)
    rintro u (⟨old, _⟩ | ⟨member, _⟩)
    · refine Or.inl ⟨old.trans ab, fun inside => aOutside ?_⟩
      exact (cluster_interval reg b).out inside (cluster_refl C b) ⟨old.le, ab.le⟩
    · refine Or.inl ⟨above_cluster reg ab bOutside member, fun inside => diff ?_⟩
      exact (cluster_eq member).trans (cluster_eq inside).symm
  by_cases same : cluster C x = cluster C y
  · rcases le_total (anchor C x) (anchor C y) with left | right
    · exact Or.inl (sameBlock same left)
    · exact Or.inr (sameBlock same.symm right)
  · have distinct : x ≠ y := fun e => same (congrArg (cluster C) e)
    rcases lt_or_gt_of_ne distinct with left | right
    · exact Or.inl (ordered same left)
    · exact Or.inr (ordered (Ne.symm same) right)

/-- An orbit phase with a common anchor enters every prefix together. -/
theorem upto_same (reg : Regular C) {x y : ℝ} (h : y ∈ cluster C x)
    (same : anchor C x = anchor C y) (z : ℝ) : x ∈ upto C z ↔ y ∈ upto C z := by
  have blockEq := cluster_eq h
  have member : x ∈ cluster C z ↔ y ∈ cluster C z := by
    constructor
    · intro hx
      rw [cluster_eq hx]
      exact h
    · intro hy
      rw [cluster_eq hy, ← blockEq]
      exact cluster_refl C x
  by_cases hx : x ∈ cluster C z
  · have hy := member.mp hx
    simp [upto, hx, hy, same]
  · have hy : y ∉ cluster C z := fun inY => hx (member.mpr inY)
    have outside : z ∉ cluster C x := fun inZ => hx (cluster_eq inZ ▸ cluster_refl C x)
    have order : x < z ↔ y < z :=
      ⟨fun xz => above_cluster reg xz outside h,
        fun yz => above_cluster reg yz (blockEq ▸ outside) (blockEq ▸ cluster_refl C x)⟩
    simpa [upto, hx, hy] using order

/-- The open prefix before the queried block is an interval. -/
theorem preceding_interval (reg : Regular C) (z : ℝ) :
    {x | x < z ∧ x ∉ cluster C z}.OrdConnected := by
  constructor
  intro a ha b hb u hu
  refine ⟨hu.2.trans_lt hb.1, fun inside => hb.2 ?_⟩
  exact (cluster_interval reg z).out inside (cluster_refl C z) ⟨hu.2, hb.1.le⟩

end Lax610153Proofs
