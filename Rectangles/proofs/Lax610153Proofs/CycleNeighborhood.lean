import Lax610153.PrefixOrder
import Lax610153Proofs.ComponentOrder
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Real.Lemmas

namespace Lax610153Proofs
open Lax610153.CyclicStrip Lax610153.PrefixOrder Lax610153.Returns

variable {s : ℕ} {c : Cycle s}

private def numberSlice (c : Cycle s) (x : ℝ) : Set ℝ :=
  {y ∈ component c.h x | c.num y = c.num x}

private theorem number_slice_shape (num : Numbering c.h c.num) {x : ℝ} (moving : c.h x ≠ x) :
    ∃ l u : ℝ, l < u ∧ (numberSlice c x = Set.Ico l u ∨ numberSlice c x = Set.Ioc l u) := by
  obtain ⟨z, zNear, I, orbit, key⟩ := num.intervals x moving
  have same : numberSlice c x = I (c.num x) := by
    ext y
    refine ⟨fun h => (key y h.1 _).mpr h.2, fun h => ?_⟩
    have near : y ∈ component c.h x := by
      rw [component_same zNear]
      exact (orbit.whole y).mpr ⟨_, h⟩
    exact ⟨near, (key y near _).mp h⟩
  obtain ⟨f, _, _, ⟨inc, ends⟩ | ⟨dec, ends⟩⟩ := orbit.ends
  · exact ⟨f (c.num x), f (c.num x + 1), inc (by omega),
      Or.inl (same.trans (ends _))⟩
  · exact ⟨f (c.num x + 1), f (c.num x), dec (by omega),
      Or.inr (same.trans (ends _))⟩

private theorem fixed_prefix {x y : ℝ} (fixed : c.h x = x) :
    y ∈ upto c x ↔ y ≤ x := by
  have singleton : cluster c x = {x} := by simp [cluster, block, fixed]
  rw [upto, singleton]
  constructor
  · rintro (⟨old, _⟩ | ⟨same, _⟩)
    · exact old.le
    · exact (Set.mem_singleton_iff.mp same).le
  · intro earlier
    rcases earlier.lt_or_eq with old | same
    · exact Or.inl ⟨old, fun h => old.ne (Set.mem_singleton_iff.mp h)⟩
    · subst y
      exact Or.inr ⟨Set.mem_singleton _, le_rfl⟩

private theorem same_number_prefix {x y : ℝ} (moving : c.h x ≠ x)
    (near : y ∈ numberSlice c x) : y ∈ upto c x ↔ y ≤ x := by
  have member : y ∈ cluster c x := by
    rw [cluster, block, if_neg moving]
    exact ⟨near.1, by rw [near.2]⟩
  have equal : offset c y = offset c x := by
    simp only [offset, near.2]
  have monotone : StrictMono ((c.h.symm : ℝ → ℝ)^[offset c x]) :=
    c.h.symm.strictMono.iterate _
  simp only [upto, Set.mem_union, Set.mem_ofPred_eq, member, not_true_eq_false,
    and_false, true_and, false_or, anchor, equal, monotone.le_iff_le]

/-- Outside a countable set of moving-slice endpoints, a cyclic prefix
agrees with the ordinary closed time half-line in a neighborhood of its
event. At a fixed event the agreement holds everywhere. -/
theorem cycle_neighborhood (regular : Regular c) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ x ∉ E, ∃ l u : ℝ, x ∈ Set.Ioo l u ∧
      ∀ y ∈ Set.Ioo l u, (y ∈ upto c x ↔ y ≤ x) := by
  let slices := numberSlice c '' {x | c.h x ≠ x}
  have disjoint : slices.PairwiseDisjoint id := by
    rintro P ⟨x, _, rfl⟩ Q ⟨z, _, rfl⟩ different
    apply Set.disjoint_left.mpr
    intro y hxy hzy
    apply different
    have sameComponent := (component_same hxy.1).trans (component_same hzy.1).symm
    have sameNumber := hxy.2.symm.trans hzy.2
    unfold numberSlice
    rw [sameComponent, sameNumber]
  have countable : slices.Countable := disjoint.countable_of_nonempty_interior (by
    rintro P ⟨x, moving, rfl⟩
    obtain ⟨l, u, hu, shape | shape⟩ := number_slice_shape regular.numbering moving
    · simpa only [id_eq, shape, interior_Ico, Set.nonempty_Ioo] using hu
    · simpa only [id_eq, shape, interior_Ioc, Set.nonempty_Ioo] using hu)
  let E := ⋃ P ∈ slices, frontier P
  have endpoints : E.Countable := countable.biUnion (by
    rintro P ⟨x, moving, rfl⟩
    obtain ⟨l, u, hu, shape | shape⟩ := number_slice_shape regular.numbering moving
    · rw [shape, frontier_Ico hu]
      exact (Set.countable_singleton u).insert l
    · rw [shape, frontier_Ioc hu]
      exact (Set.countable_singleton u).insert l)
  refine ⟨E, endpoints, fun x away => ?_⟩
  by_cases fixed : c.h x = x
  · exact ⟨x - 1, x + 1, ⟨by linarith, by linarith⟩, fun _ _ => fixed_prefix fixed⟩
  · have self : x ∈ numberSlice c x := ⟨component_self.mpr fixed, rfl⟩
    have nf : x ∉ frontier (numberSlice c x) :=
      fun h => away (Set.mem_iUnion₂.mpr ⟨_, ⟨x, fixed, rfl⟩, h⟩)
    have int : x ∈ interior (numberSlice c x) := by
      by_contra no
      exact nf ⟨subset_closure self, no⟩
    obtain ⟨l, u, hx, inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp int)
    exact ⟨l, u, hx, fun _ hy => same_number_prefix fixed (inside hy)⟩

end Lax610153Proofs
