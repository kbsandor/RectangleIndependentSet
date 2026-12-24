import Lax610153Proofs.GapCells
import Lax610153.Intervals

namespace Lax610153Proofs
open Lax610153.Intervals

private theorem no_interval_endpoints {l r a b : ℝ}
    (left : a ∉ Set.Ioo l r) (right : b ∉ Set.Ioo l r) :
    Set.Ioo l r ⊆ Set.Icc a b ∨ Disjoint (Set.Ioo l r) (Set.Icc a b) := by
  by_cases meet : (Set.Ioo l r ∩ Set.Icc a b).Nonempty
  · obtain ⟨x, hx, hx'⟩ := meet
    left
    intro y hy
    constructor
    · by_contra ha
      exact left ⟨hy.1.trans (lt_of_not_ge ha), hx'.1.trans_lt hx.2⟩
    · by_contra hb
      exact right ⟨hx.1.trans_le hx'.2, (lt_of_not_ge hb).trans hy.2⟩
  · right
    exact Set.disjoint_left.mpr fun y hy hy' => meet ⟨y, hy, hy'⟩

/-- Endpoints of the given closed intervals divide the ambient interval into
open gaps and singleton points. Each cell has constant membership in every given interval. -/
theorem atoms {ι : Type} {S : Set ι} {l r : ℝ} (lt : l < r) (fin : S.Finite)
    (W : ι → Set ℝ) (closed : ∀ i ∈ S, interval (W i)) :
    ∃ U : Set (Set ℝ), U.Finite ∧ U.ncard ≤ 4 * S.ncard + 3 ∧
      (∀ I ∈ U, I.Nonempty ∧ I.OrdConnected) ∧ U.PairwiseDisjoint id ∧
      ⋃₀ U = Set.Icc l r ∧ ∀ I ∈ U, ∀ i ∈ S, I ⊆ W i ∨ Disjoint I (W i) := by
  classical
  choose! a b _ spans using closed
  let ends := a '' S ∪ b '' S
  let G := ends ∩ Set.Ioo l r
  have finEnds : ends.Finite := (fin.image a).union (fin.image b)
  have finG : G.Finite := finEnds.subset Set.inter_subset_left
  have countG : G.ncard ≤ 2 * S.ncard := by
    have ca : (a '' S).ncard ≤ S.ncard := Set.ncard_image_le fin
    have cb : (b '' S).ncard ≤ S.ncard := Set.ncard_image_le fin
    have both := Set.ncard_union_le (a '' S) (b '' S)
    have incl := Set.ncard_le_ncard (show G ⊆ ends from Set.inter_subset_left) finEnds
    change G.ncard ≤ _
    change (a '' S ∪ b '' S).ncard ≤ (a '' S).ncard + (b '' S).ncard at both
    change G.ncard ≤ (a '' S ∪ b '' S).ncard at incl
    omega
  obtain ⟨Z, finZ, countZ, valid, apart, cover, _⟩ :=
    gap_cells lt finG (fun _ hx => hx.2)
  let points := insert l (insert r G)
  let slot (z : ℝ × ℝ) := Set.Ioo z.1 z.2
  let point (t : ℝ) : Set ℝ := {t}
  let gaps := slot '' Z
  let singles := point '' points
  let U := gaps ∪ singles
  have finPoints : points.Finite := (finG.insert r).insert l
  have countPoints : points.ncard ≤ G.ncard + 2 := by
    have first := Set.ncard_insert_le l (insert r G)
    have second := Set.ncard_insert_le r G
    dsimp only [points]
    omega
  have portEnds {z : ℝ × ℝ} (hz : z ∈ Z) : z.1 ∈ points ∧ z.2 ∈ points := by
    obtain ⟨_, _, _, lo, hi, _⟩ := valid z hz
    refine ⟨?_, Set.mem_insert_of_mem l hi⟩
    rcases Set.mem_insert_iff.mp lo with eq | hG
    · exact Set.mem_insert_iff.mpr (Or.inl eq)
    · exact Set.mem_insert_of_mem l (Set.mem_insert_of_mem r hG)
  have avoidPoints {z : ℝ × ℝ} (hz : z ∈ Z) {t : ℝ} (ht : t ∈ points) : t ∉ slot z := by
    intro h
    obtain ⟨lo, _, hi, _, _, dis⟩ := valid z hz
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact (not_lt_of_ge lo) h.1
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact (not_lt_of_ge hi) h.2
    · exact Set.disjoint_left.mp dis h ht
  have gapPointDisjoint {z : ℝ × ℝ} (hz : z ∈ Z) {t : ℝ} (ht : t ∈ points) :
      Disjoint (slot z) (point t) := by
    apply Set.disjoint_left.mpr
    intro x hx hp
    have eq := Set.mem_singleton_iff.mp hp
    exact avoidPoints hz ht (eq ▸ hx)
  refine ⟨U, (finZ.image _).union (finPoints.image _), ?_, ?_, ?_, ?_, ?_⟩
  · have cGaps : gaps.ncard ≤ Z.ncard := Set.ncard_image_le finZ
    have cSingles : singles.ncard ≤ points.ncard := Set.ncard_image_le finPoints
    have sum := Set.ncard_union_le gaps singles
    change (gaps ∪ singles).ncard ≤ _
    omega
  · rintro _ (⟨z, hz, rfl⟩ | ⟨t, _, rfl⟩)
    · obtain ⟨x, low, high⟩ := exists_between (valid z hz).2.1
      exact ⟨⟨x, low, high⟩, Set.ordConnected_Ioo⟩
    · exact ⟨Set.singleton_nonempty _, Set.ordConnected_singleton⟩
  · intro I hI J hJ ne
    rcases hI with ⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      rcases hJ with ⟨w, hw, rfl⟩ | ⟨y, hy, rfl⟩
    · have dz : z ≠ w := fun eq => ne (congrArg slot eq)
      apply Set.disjoint_left.mpr
      intro t ht ht'
      rcases apart z hz w hw dz with zw | wz
      · exact (not_lt_of_ge zw) (ht'.1.trans ht.2)
      · exact (not_lt_of_ge wz) (ht.1.trans ht'.2)
    · exact gapPointDisjoint hz hy
    · exact (gapPointDisjoint hw hx).symm
    · apply Set.disjoint_left.mpr
      intro t ht ht'
      exact ne (congrArg point ((Set.mem_singleton_iff.mp ht).symm.trans (Set.mem_singleton_iff.mp ht')))
  · ext t
    constructor
    · intro ht
      obtain ⟨I, hI, htI⟩ := Set.mem_sUnion.mp ht
      rcases hI with ⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩
      · obtain ⟨lo, _, hi, _, _, _⟩ := valid z hz
        exact ⟨lo.trans htI.1.le, htI.2.le.trans hi⟩
      · have eq : t = x := Set.mem_singleton_iff.mp htI
        subst x
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact ⟨le_rfl, lt.le⟩
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact ⟨lt.le, le_rfl⟩
        · exact Set.Ioo_subset_Icc_self hx.2
    · intro ht
      by_cases hp : t ∈ points
      · exact Set.mem_sUnion.mpr ⟨point t, Or.inr ⟨t, hp, rfl⟩, Set.mem_singleton _⟩
      · obtain ⟨z, hz, hclosed⟩ := cover t ht
        have ep := portEnds hz
        have low := lt_of_le_of_ne hclosed.1 (fun eq => hp (eq ▸ ep.1))
        have high := lt_of_le_of_ne hclosed.2 (fun eq => hp (eq.symm ▸ ep.2))
        exact Set.mem_sUnion.mpr ⟨slot z, Or.inl ⟨z, hz, rfl⟩, ⟨low, high⟩⟩
  · intro I hI i hi
    rcases hI with ⟨z, hz, rfl⟩ | ⟨t, _, rfl⟩
    · have clear {x : ℝ} (hx : x ∈ ends) : x ∉ slot z := by
        intro hit
        obtain ⟨lo, _, high, _, _, dis⟩ := valid z hz
        exact Set.disjoint_left.mp dis hit ⟨hx, lo.trans_lt hit.1, hit.2.trans_le high⟩
      rw [spans i hi]
      exact no_interval_endpoints (clear (Or.inl ⟨i, hi, rfl⟩)) (clear (Or.inr ⟨i, hi, rfl⟩))
    · by_cases ht : t ∈ W i
      · exact Or.inl (Set.singleton_subset_iff.mpr ht)
      · exact Or.inr (Set.disjoint_singleton_left.mpr ht)

end Lax610153Proofs
