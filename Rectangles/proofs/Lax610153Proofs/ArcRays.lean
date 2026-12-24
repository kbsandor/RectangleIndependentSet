import Lax610153.BoundaryRays
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.LinkChains Lax610153.BoundaryRays

private theorem open_link_coordinate {a b p : ℝ}
    (hp : p ∈ Set.uIcc a b) (left : p ≠ a) (right : p ≠ b) :
    ∀ s, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, offset p t s ∈ Set.uIcc a b := by
  have lo : min a b < p := lt_of_le_of_ne hp.1 (min_choice a b |>.elim
    (fun h => fun e => left (e.symm.trans h)) (fun h => fun e => right (e.symm.trans h)))
  have hi : p < max a b := lt_of_le_of_ne hp.2 (max_choice a b |>.elim
    (fun h => fun e => left (e.trans h)) (fun h => fun e => right (e.trans h)))
  intro s
  cases s
  · refine ⟨p - min a b, sub_pos.mpr lo, ?_⟩
    intro t ht
    exact ⟨by simpa [offset] using (le_of_lt (by linarith only [ht.2] : min a b < p-t)),
      by simpa [offset] using (le_of_lt (by linarith only [ht.1, hi] : p-t < max a b))⟩
  · refine ⟨max a b - p, sub_pos.mpr hi, ?_⟩
    intro t ht
    exact ⟨by simpa [offset] using (le_of_lt (by linarith only [ht.1, lo] : min a b < p+t)),
      by simpa [offset] using (le_of_lt (by linarith only [ht.2] : p+t < max a b))⟩

private theorem offset_ne {k t : ℝ} (ht : 0 < t) (s : Bool) : offset k t s ≠ k := by
  cases s <;> simp only [offset, Bool.false_eq_true, if_false, if_true] <;> linarith

private theorem local_link_rays {a b p : Point} (axis : aligned a b)
    (hit : p ∈ Set.uIcc a b) (left : p ≠ a) (right : p ≠ b) :
    ∃ v : Bool, (∀ s, germ (Set.uIcc a b) p v s) ∧
      ∀ s t, 0 < t → ray p (!v) s t ∉ Set.uIcc a b := by
  rw [Set.uIcc_prod_eq] at hit ⊢
  rcases axis with fixed | fixed
  · have fixedP : p.1 = a.1 := by simpa [← fixed] using hit.1
    have neqLeft : p.2 ≠ a.2 := fun eq => left (Prod.ext fixedP eq)
    have neqRight : p.2 ≠ b.2 := fun eq => right (Prod.ext (fixedP.trans fixed) eq)
    refine ⟨true, ?_, ?_⟩
    · intro s
      obtain ⟨δ, pos, vary⟩ := open_link_coordinate hit.2 neqLeft neqRight s
      exact ⟨δ, pos, fun t ht => ⟨hit.1, vary t ht⟩⟩
    · intro s t ht hr
      have h : offset p.1 t s = a.1 := by
        simpa [ray, ← fixed] using hr.1
      exact offset_ne ht s (h.trans fixedP.symm)
  · have fixedP : p.2 = a.2 := by simpa [← fixed] using hit.2
    have neqLeft : p.1 ≠ a.1 := fun eq => left (Prod.ext eq fixedP)
    have neqRight : p.1 ≠ b.1 := fun eq => right (Prod.ext eq (fixedP.trans fixed))
    refine ⟨false, ?_, ?_⟩
    · intro s
      obtain ⟨δ, pos, vary⟩ := open_link_coordinate hit.1 neqLeft neqRight s
      exact ⟨δ, pos, fun t ht => ⟨vary t ht, hit.2⟩⟩
    · intro s t ht hr
      have h : offset p.2 t s = a.2 := by
        simpa [ray, ← fixed] using hr.2
      exact offset_ne ht s (h.trans fixedP.symm)

private theorem ray_dist (p : Point) (v s : Bool) {t : ℝ} (ht : 0 ≤ t) :
    dist (ray p v s t) p = t := by
  obtain ⟨x, y⟩ := p
  cases v <;> cases s <;>
    simp only [ray, offset, Bool.false_eq_true, if_false, if_true,
      dist_prod_same_left, dist_prod_same_right, Real.dist_eq] <;>
    simp only [show x - t - x = -t by ring, show x + t - x = t by ring,
      show y - t - y = -t by ring, show y + t - y = t by ring, abs_neg, abs_of_nonneg ht]

/-- At a nonvertex point of a simple orthogonal chain, the only local
directions of its trace are the two directions along the incident link. -/
theorem arc_rays {l : ℕ} {x : ℕ → Point} {p : Point}
    (axis : axisChain Set.univ l x) (simple : simpleChain l x)
    (hit : p ∈ trace l x) (away : p ∉ vertices l x) :
    ∃ v : Bool, (∀ s, germ (trace l x) p v s) ∧
      ∀ s, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, ray p (!v) s t ∉ trace l x := by
  obtain ⟨i, hi, onLink⟩ := hit
  have noVertex (j : ℕ) (hj : j ≤ l) : p ≠ x j :=
    fun eq => away ⟨j, hj, eq.symm⟩
  have unique (j : ℕ) (hj : j < l) (meet : p ∈ Set.uIcc (x j) (x (j+1))) : j = i := by
    rcases lt_trichotomy j i with before | equal | after
    · exact False.elim (noVertex i hi.le (simple.2 j i before hi p meet onLink).2)
    · exact equal
    · exact False.elim (noVertex j hj.le (simple.2 i j after hj p onLink meet).2)
  let other := (Finset.range l).erase i
  let K : Region := ⋃ j ∈ other, Set.uIcc (x j) (x (j+1))
  have closed : IsClosed K := isClosed_biUnion_finset fun _ _ => by
    rw [Set.uIcc_prod_eq]
    exact isClosed_Icc.prod isClosed_Icc
  have outside : p ∉ K := by
    intro touch
    obtain ⟨j, hj, meet⟩ := Set.mem_iUnion₂.mp touch
    rw [Finset.mem_erase, Finset.mem_range] at hj
    exact hj.1 (unique j hj.2 meet)
  obtain ⟨δ, pos, disj⟩ := Metric.isOpen_iff.mp closed.isOpen_compl p outside
  obtain ⟨v, along, across⟩ := local_link_rays (axis i hi).1 onLink
    (noVertex i hi.le) (noVertex (i+1) hi)
  refine ⟨v, ?_, ?_⟩
  · intro s
    obtain ⟨d, hd, contains⟩ := along s
    exact ⟨d, hd, fun t ht => ⟨i, hi, contains t ht⟩⟩
  · refine fun s => ⟨δ, pos, ?_⟩
    intro t ht touch
    obtain ⟨j, hj, onJ⟩ := touch
    by_cases eq : j = i
    · subst j
      exact across s t ht.1 onJ
    · have near : ray p (!v) s t ∈ Metric.ball p δ := by
        rw [Metric.mem_ball, ray_dist p (!v) s ht.1.le]
        exact ht.2
      exact disj near (Set.mem_iUnion₂.mpr ⟨j,
        Finset.mem_erase.mpr ⟨eq, Finset.mem_range.mpr hj⟩, onJ⟩)

end Lax610153Proofs
