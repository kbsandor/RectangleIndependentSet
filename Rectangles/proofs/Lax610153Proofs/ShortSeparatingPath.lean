import Lax610153.ShortSeparatingPath
import Lax610153Proofs.WindingWalk
import Lax610153Proofs.ArcApproaches

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.SegmentTrees Lax610153.Shells
open Lax610153.Winding Lax610153.DiskCuts Lax610153.LinkChains Lax610153.Guides
open Lax610153.Detours Lax610153.GridNetwork Lax610153.ShortSeparatingPath
open scoped Classical

private theorem boundary_free_part {n : ℕ} {X : Family n} {Q : Fin n → Box ℝ}
    {P : Region} (disk : IsDisk P) (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P)
    {z : Point} (hz : z ∈ frontier P) : z ∈ freePart P X Q := by
  refine ⟨(region_isClosed disk.1).frontier_subset hz, ?_⟩
  intro covered
  obtain ⟨i, hi, hit⟩ := Set.mem_iUnion₂.mp covered
  exact hz.2 (interior_mono (fit i hi) hit)

private theorem short_path_from_middle {n : ℕ} {R : Fin n → Box ℕ}
    {V X : Family n} {F P : Region} {p q : Point}
    {Q : Fin n → Box ℝ} {S : Fin n → Segment} {T : Family n} {k : ℕ}
    (h : ShellFamily R V F Q) (disk : IsDisk P) (sub : X ⊆ V)
    (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P) (sep : balanced P p q)
    (long : middle P V X Q S T k p q) :
    HasPath P X Q S T k := by
  let free := freePart P X Q
  let marks := marked P V Q
  refine ⟨p, q, sep, Or.inr ?_⟩
  obtain ⟨l, len, x, walk, _, atA, atB, left, right, far⟩ := long
  obtain ⟨m, hm, y, axis, simple, first, last, sublinks⟩ := erase_loops walk.1
  let a := x 0
  let b := x l
  let K := insert a (Lax610153.LinkChains.trace m y)
  have insideK : K ⊆ P := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨i, hi, hit⟩
    · exact atA.1.1
    · exact (axis i hi).2 hit
  have middleArc : arc a b ((k+3)^2+1) K :=
    ⟨m, hm.trans len, y, fun i hi => ⟨(axis i hi).1, Set.subset_univ _⟩,
      simple, first, last, rfl⟩
  have sparseMiddle (i : ℕ) (hi : i < m) : sparse S T (Set.uIcc (y i) (y (i+1))) := by
    obtain ⟨j, hj, included⟩ := sublinks i hi
    unfold sparse
    apply (Finset.card_le_card ?_).trans (walk.2.1 j hj).1
    intro v hv
    obtain ⟨hT, z, inLink, inSeg⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hT, z, included inLink, inSeg⟩
  have markedOnly (z : Point) (hz : z ∈ K) (mark : z ∈ marks) : z = a ∨ z = b := by
    rcases Set.mem_insert_iff.mp hz with same | ⟨i, hi, hit⟩
    · exact Or.inl same
    obtain ⟨j, hj, included⟩ := sublinks i hi
    have endpt : z ∈ ({x j, x (j+1)} : Set Point) := by
      by_contra no
      exact Set.disjoint_left.mp (walk.2.1 j hj).2 ⟨included hit, no⟩ mark
    rcases Set.mem_insert_iff.mp endpt with same | lastPoint
    · by_cases zero : j = 0
      · exact Or.inl (same.trans (congrArg x zero))
      · exact ((walk.2.2 j (by omega) hj) (same ▸ mark)).elim
    · have next := Set.mem_singleton_iff.mp lastPoint
      by_cases final : j+1 = l
      · exact Or.inr (next.trans (congrArg x final))
      · exact ((walk.2.2 (j+1) (by omega) (by omega)) (next ▸ mark)).elim
  have pIn : p ∈ free ∩ marks := ⟨boundary_free_part disk fit sep.1, Or.inl sep.1⟩
  obtain ⟨A, subA, arcA⟩ := arc_of_reaches pIn left
  obtain ⟨D, subD, arcD⟩ := arc_of_reaches atB (reaches_symm right)
  have disj : Disjoint A D := by
    apply Set.disjoint_left.mpr
    intro z hz hd
    have go := (arc_point_routes arcA (subA.trans Set.inter_subset_left) hz).1
    have leave := (arc_point_routes arcD (subD.trans Set.inter_subset_left) hd).2
    exact far (reaches_mono (reaches_trans go leave) (by decide))
  have joinLeft (z : Point) (hz : z ∈ A) (hk : z ∈ K) : z = a := by
    rcases markedOnly z hk (subA hz).2 with same | same
    · exact same
    · exact (Set.disjoint_left.mp disj hz (same.symm ▸ (arc_ends arcD).1)).elim
  have joinRight (z : Point) (hz : z ∈ A ∪ K) (hd : z ∈ D) : z = b := by
    rcases hz with ha | hk
    · exact (Set.disjoint_left.mp disj ha hd).elim
    rcases markedOnly z hk (subD hd).2 with same | same
    · exact (Set.disjoint_left.mp disj (same.symm ▸ (arc_ends arcA).2) hd).elim
    · exact same
  have full := arc_join (arc_join arcA middleArc joinLeft) arcD joinRight
  refine ⟨a, b, A, K, D, arcA, arcD, subA.trans Set.inter_subset_left,
    subD.trans Set.inter_subset_left, ?_, insideK, ?_,
    ⟨m, hm.trans len, y, axis, simple, first, last, rfl, sparseMiddle⟩,
    arc_mono full (by omega)⟩
  · intro i hi
    obtain ⟨inX, inP⟩ := Finset.mem_filter.mp hi
    have inV := sub inX
    have int : i ∈ fresh V Q P := Finset.mem_filter.mpr ⟨inV, inP⟩
    have disjointMark : Disjoint marks (boxSet (Q i)) := by
      apply Set.disjoint_left.mpr
      intro z hz hzShell
      rcases hz with rim | shell
      · exact rim.2 (inP hzShell)
      · obtain ⟨j, hj, zj⟩ := Set.mem_iUnion₂.mp shell
        obtain ⟨jV, jNot⟩ := Finset.mem_sdiff.mp hj
        have ne : j ≠ i := fun same => jNot (same.symm ▸ int)
        exact Set.disjoint_left.mp (h.separate jV inV ne) zj hzShell
    exact ⟨disjointMark.mono_left (subA.trans Set.inter_subset_right),
      disjointMark.mono_left (subD.trans Set.inter_subset_right)⟩
  · intro i hi z hz
    obtain ⟨inX, outX⟩ := Finset.mem_sdiff.mp hi
    have outV : i ∉ fresh V Q P := by
      intro inV
      exact outX (Finset.mem_filter.mpr ⟨inX, (Finset.mem_filter.mp inV).2⟩)
    exact markedOnly z hz.1 (Or.inr (Set.mem_iUnion₂.mpr
      ⟨i, Finset.mem_sdiff.mpr ⟨sub inX, outV⟩, hz.2⟩))

/-- Lemma 3.3. The winding walk yields a simple free arc, or a simple
concatenation of the two free approaches with the sparse middle arc. -/
theorem short_separating_path {n : ℕ} {R : Fin n → Box ℕ} {V X : Family n} {F P : Region}
    {Q : Fin n → Box ℝ} {S : Fin n → Segment} {T : Family n} {k : ℕ}
    (h : ShellFamily R V F Q) (disk : IsDisk P)
    (inside : P ⊆ F) (large : 32 ≤ sides P) (sub : X ⊆ V)
    (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P) (isolated : isolates S T F k) :
    HasPath P X Q S T k := by
  obtain ⟨p, q, sep, short | long⟩ := winding_walk h disk inside large sub fit isolated
  · exact ⟨p, q, sep, Or.inl (arc_of_reaches (boundary_free_part disk fit sep.1) short)⟩
  · exact short_path_from_middle h disk sub fit sep long

end Lax610153Proofs
