import Lax610153.Shortcuts
import Lax610153Proofs.AxisLinks
import Lax610153Proofs.GapSep
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Algebra.MulAction

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.LinkChains Lax610153.Shortcuts
open scoped Classical

theorem trace_compact (l : ℕ) (x : ℕ → Point) : IsCompact (trace l x) := by
  have eq : trace l x = ⋃ i ∈ Finset.range l, Set.uIcc (x i) (x (i+1)) := by
    ext p
    constructor
    · rintro ⟨i,hi,hp⟩
      exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,hp⟩
    · intro hp
      obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp hp
      exact ⟨i,Finset.mem_range.mp hi,hp⟩
  rw [eq]
  apply Finset.isCompact_biUnion
  intro i _
  rw [Set.uIcc_prod_eq]
  exact isCompact_uIcc.prod isCompact_uIcc

/-- The hull adds just the finitely many boxes that meet the given set. -/
theorem shortcut_hull_compact {n : ℕ} {A : Family n} {Q : Fin n → Box ℝ} {Z : Region}
    (compact : IsCompact Z) : IsCompact (hull A Q Z) := by
  let R := A.filter fun i => (Z ∩ boxSet (Q i)).Nonempty
  have eq : hull A Q Z = Z ∪ ⋃ i ∈ R, boxSet (Q i) := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl | ⟨i,hi,inP,inQ⟩⟩
      · exact Or.inl hq
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,q,hq,inQ⟩,inP⟩)
    · rintro (hp | hp)
      · exact ⟨p,hp,Or.inl rfl⟩
      · obtain ⟨i,hi,inP⟩ := Set.mem_iUnion₂.mp hp
        obtain ⟨hiA,q,hq,inQ⟩ := Finset.mem_filter.mp hi
        exact ⟨q,hq,Or.inr ⟨i,hiA,inP,inQ⟩⟩
  rw [eq]
  exact compact.union (Finset.isCompact_biUnion R (fun _ _ => isCompact_Icc.prod isCompact_Icc))

private theorem real_line_image (a b : ℝ) :
    AffineMap.lineMap a b '' Set.Icc (0 : ℝ) 1 = Set.uIcc a b :=
  (segment_eq_image_lineMap ℝ a b).symm.trans (segment_eq_uIcc a b)

private theorem line_coordinates (p q : Point) (t : ℝ) :
    AffineMap.lineMap p q t =
      (AffineMap.lineMap p.1 q.1 t, AffineMap.lineMap p.2 q.2 t) := by
  ext <;> simp [AffineMap.lineMap_apply_module']

private theorem aligned_line_image {p q : Point} (axis : aligned p q) :
    AffineMap.lineMap p q '' Set.Icc (0 : ℝ) 1 = Set.uIcc p q := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    rw [line_coordinates, Set.uIcc_prod_eq]
    exact ⟨real_line_image p.1 q.1 ▸ Set.mem_image_of_mem _ ht,
      real_line_image p.2 q.2 ▸ Set.mem_image_of_mem _ ht⟩
  · intro z hz
    rw [Set.uIcc_prod_eq] at hz
    rcases axis with vertical | horizontal
    · have fixed : z.1 = p.1 := by simpa [← vertical] using hz.1
      obtain ⟨t,ht,eq⟩ := (Set.mem_image _ _ _).mp ((real_line_image p.2 q.2).symm ▸ hz.2)
      refine ⟨t,ht,?_⟩
      rw [line_coordinates]
      exact Prod.ext (by simp [← vertical,fixed]) eq
    · have fixed : z.2 = p.2 := by simpa [← horizontal] using hz.2
      obtain ⟨t,ht,eq⟩ := (Set.mem_image _ _ _).mp ((real_line_image p.1 q.1).symm ▸ hz.1)
      refine ⟨t,ht,?_⟩
      rw [line_coordinates]
      exact Prod.ext eq (by simp [← horizontal,fixed])

/-- First contact along an aligned link is unique on its initial
portion and cannot be in the interior of the closed target. -/
theorem first_link_contact {H : Region} (closed : IsClosed H) {p q : Point}
    (axis : aligned p q) (out : p ∉ H) (hit : q ∈ H) :
    ∃ u ∈ Set.uIcc p q, u ∈ H ∧
      (∀ z ∈ Set.uIcc p u, z ∈ H → z = u) ∧ u ∉ interior H := by
  let line : ℝ → Point := AffineMap.lineMap p q
  have cont : Continuous line := by
    change Continuous (fun t : ℝ => AffineMap.lineMap p q t)
    simp only [AffineMap.lineMap_apply_module']
    exact (continuous_id.smul continuous_const).add continuous_const
  let E := line ⁻¹' H
  have start : 0 ∉ E := by simpa [E,line] using out
  have finish : 1 ∈ E := by simpa [E,line] using hit
  obtain ⟨t,ht,hE,before⟩ := first_contact (closed.preimage cont) start zero_lt_one finish
  let u := line t
  have hu : u ∈ Set.uIcc p q := aligned_line_image axis ▸
    Set.mem_image_of_mem line (show t ∈ Set.Icc 0 1 from ⟨ht.1.le,ht.2⟩)
  have alignedPU : aligned p u := (axis_interval axis Set.left_mem_uIcc hu).1
  refine ⟨u,hu,hE,?_,?_⟩
  · intro z hz inH
    obtain ⟨v,hv,eq⟩ := (Set.mem_image _ _ _).mp ((aligned_line_image alignedPU).symm ▸ hz)
    change AffineMap.lineMap p (AffineMap.lineMap p q t) v = z at eq
    rw [AffineMap.lineMap_lineMap_right] at eq
    have nonnegative := mul_nonneg hv.1 ht.1.le
    have upper := mul_le_of_le_one_left ht.1.le hv.2
    by_cases earlier : v*t < t
    · exact (before (v*t) ⟨nonnegative,earlier⟩ (show AffineMap.lineMap p q (v*t) ∈ H from eq.symm ▸ inH)).elim
    · have timeEq : v*t = t := le_antisymm upper (le_of_not_gt earlier)
      rw [timeEq] at eq
      exact eq.symm
  · intro inside
    have close : t ∈ closure (Set.Ico (0 : ℝ) t) := by
      rw [closure_Ico ht.1.ne]
      exact ⟨ht.1.le,le_rfl⟩
    have openPre : IsOpen (line ⁻¹' interior H) := isOpen_interior.preimage cont
    obtain ⟨v,hv,earlier⟩ := mem_closure_iff.mp close _ openPre (show t ∈ line ⁻¹' interior H from inside)
    exact before v earlier (show line v ∈ H from interior_subset (show line v ∈ interior H from hv))

/-- With disjoint shells, any shell containing a hull point is itself
included in the hull. -/
theorem hull_box_of_mem {n : ℕ} {A : Family n} {Q : Fin n → Box ℝ} {Z : Region}
    (apart : (A : Set (Fin n)).PairwiseDisjoint (fun i => boxSet (Q i)))
    {i : Fin n} (hi : i ∈ A) {u : Point} (hullU : u ∈ hull A Q Z) (inI : u ∈ boxSet (Q i)) :
    boxSet (Q i) ⊆ hull A Q Z := by
  obtain ⟨z,hz,rfl | ⟨j,hj,inJ,zJ⟩⟩ := hullU
  · exact fun p hp => ⟨u,hz,Or.inr ⟨i,hi,hp,inI⟩⟩
  · have eq : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp (apart hi hj ne) inI inJ
    subst j
    exact fun p hp => ⟨z,hz,Or.inr ⟨i,hi,hp,zJ⟩⟩

/-- The first shortcut contact lies on the boundary of every shell
containing it. The shells are pairwise disjoint as in §2.5. -/
theorem first_shortcut {n : ℕ} {A : Family n} {Q : Fin n → Box ℝ} {Z : Region}
    (compact : IsCompact Z) (apart : (A : Set (Fin n)).PairwiseDisjoint (fun i => boxSet (Q i)))
    {p q : Point} (axis : aligned p q) (out : p ∉ hull A Q Z) (hit : q ∈ hull A Q Z) :
    ∃ u ∈ Set.uIcc p q, u ∈ hull A Q Z ∧
      (∀ z ∈ Set.uIcc p u, z ∈ hull A Q Z → z = u) ∧
      ∀ i ∈ A, u ∉ interior (boxSet (Q i)) := by
  obtain ⟨u,hu,inHull,first,notInterior⟩ :=
    first_link_contact (shortcut_hull_compact compact).isClosed axis out hit
  refine ⟨u,hu,inHull,first,?_⟩
  intro i hi inside
  exact notInterior (interior_mono (hull_box_of_mem apart hi inHull (interior_subset inside)) inside)

end Lax610153Proofs
