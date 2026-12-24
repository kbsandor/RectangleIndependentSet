import Lax610153Proofs.OpenedBlocks

namespace Lax610153Proofs
open scoped BigOperators Classical

private noncomputable def block_code (J : Set ℝ) (x : ℝ) : ℕ :=
  if x ∈ J then 1 else if ∃ y ∈ J, y < x then 2 else 0

private theorem block_code_bound (J : Set ℝ) (x : ℝ) : block_code J x ≤ 2 := by
  unfold block_code
  split <;> try decide
  split <;> decide

private theorem block_code_one (J : Set ℝ) (x : ℝ) : block_code J x = 1 ↔ x ∈ J := by
  by_cases hx : x ∈ J
  · simp [block_code, hx]
  · by_cases left : ∃ y ∈ J, y < x <;> simp [block_code, hx, left]

private theorem block_code_mono {J : Set ℝ} (interval : J.OrdConnected) :
    Monotone (block_code J) := by
  intro x y xy
  by_cases hx : x ∈ J
  · by_cases hy : y ∈ J
    · simp [block_code, hx, hy]
    · have xy' : x < y := lt_of_le_of_ne xy (fun eq => hy (eq ▸ hx))
      simp [block_code, hx, hy, show ∃ z ∈ J, z < y from ⟨x, hx, xy'⟩]
  · by_cases left : ∃ z ∈ J, z < x
    · obtain ⟨z, hz, zx⟩ := left
      have no : y ∉ J := fun hy => hx (interval.out hz hy ⟨zx.le, xy⟩)
      simp [block_code, hx, no, show ∃ z ∈ J, z < x from ⟨z, hz, zx⟩,
        show ∃ z ∈ J, z < y from ⟨z, hz, zx.trans_le xy⟩]
    · simp [block_code, hx, left]

private theorem ordered_blocks {b c : Set ℝ} (apart : Disjoint b c)
    (bOrder : b.OrdConnected) (cOrder : c.OrdConnected)
    {x y u v : ℝ} (xb : x ∈ b) (yc : y ∈ c) (xy : x ≤ y)
    (ub : u ∈ b) (vc : v ∈ c) : u ≤ v := by
  have uy : u < y := lt_of_not_ge (fun yu =>
    Set.disjoint_left.mp apart (bOrder.out xb ub ⟨xy, yu⟩) yc)
  exact (lt_of_not_ge (fun vu =>
    Set.disjoint_left.mp apart ub (cOrder.out vc yc ⟨vu, uy.le⟩))).le

/-- Partition an interval without splitting any given block. A block cut
by some test is isolated. All other pieces are constant on every test. -/
theorem block_remainder {I : Set ℝ} {B F : Set (Set ℝ)}
    (interval : I.OrdConnected) (cover : ⋃₀ B = I) (apart : B.PairwiseDisjoint id)
    (blocks : ∀ b ∈ B, b.Nonempty ∧ b.OrdConnected)
    (finite : F.Finite) (tests : ∀ J ∈ F, J.OrdConnected) :
    let opened := {b ∈ B | ∃ J ∈ F, ∃ x ∈ b, x ∈ J ∧ ∃ y ∈ b, y ∉ J}
    ∃ C : Set (Set ℝ), C.Finite ∧ C.ncard ≤ 6 * F.ncard + 1 ∧
      (∀ c ∈ C, c.Nonempty ∧ c.OrdConnected) ∧ C.PairwiseDisjoint id ∧ ⋃₀ C = I ∧
      (∀ b ∈ B, ∃ c ∈ C, b ⊆ c) ∧
      (∀ c ∈ C, c ∈ opened ∨ ∀ J ∈ F, c ⊆ J ∨ Disjoint c J) := by
  intro opened
  have openedData : opened.Finite ∧ opened.ncard ≤ 2 * F.ncard :=
    opened_blocks apart (fun b hb => (blocks b hb).2) finite tests
  let K := F ∪ opened
  have keyFinite : K.Finite := finite.union openedData.1
  have keyCount : K.ncard ≤ 3 * F.ncard := by
    have h := Set.ncard_union_le F opened
    have op := openedData.2
    change (F ∪ opened).ncard ≤ _
    omega
  have keyOrder (J : Set ℝ) (hJ : J ∈ K) : J.OrdConnected := by
    rcases hJ with hJ | hJ
    · exact tests J hJ
    · exact (blocks J hJ.1).2
  have find (x : ℝ) (hx : x ∈ I) : ∃ b ∈ B, x ∈ b :=
    Set.mem_sUnion.mp (cover.symm ▸ hx)
  have memberI {b : Set ℝ} (hb : b ∈ B) {x : ℝ} (hx : x ∈ b) : x ∈ I :=
    cover ▸ Set.mem_sUnion.mpr ⟨b, hb, hx⟩
  let cell (x : ℝ) : Set ℝ := if hx : x ∈ I then (find x hx).choose else ∅
  have cellSpec {x : ℝ} (hx : x ∈ I) : cell x ∈ B ∧ x ∈ cell x := by
    dsimp only [cell]
    rw [dif_pos hx]
    exact (find x hx).choose_spec
  have uniqueCell {x : ℝ} (hx : x ∈ I) {b : Set ℝ} (hb : b ∈ B) (xb : x ∈ b) :
      cell x = b := by
    by_contra ne
    exact Set.disjoint_left.mp (apart (cellSpec hx).1 hb ne) (cellSpec hx).2 xb
  let pivot (b : Set ℝ) : ℝ := if hb : b.Nonempty then hb.choose else 0
  let rep (x : ℝ) := pivot (cell x)
  have repMem {x : ℝ} (hx : x ∈ I) : rep x ∈ cell x := by
    have ne := (blocks (cell x) (cellSpec hx).1).1
    dsimp only [rep, pivot]
    rw [dif_pos ne]
    exact ne.choose_spec
  have repOrder : MonotoneOn rep I := by
    intro x hx y hy xy
    by_cases same : cell x = cell y
    · exact (congrArg pivot same).le
    · exact ordered_blocks (apart (cellSpec hx).1 (cellSpec hy).1 same)
        (blocks _ (cellSpec hx).1).2 (blocks _ (cellSpec hy).1).2
        (cellSpec hx).2 (cellSpec hy).2 xy (repMem hx) (repMem hy)
  let score (x : ℝ) := ∑ J ∈ keyFinite.toFinset, block_code J (rep x)
  have scoreOrder : MonotoneOn score I := by
    intro x hx y hy xy
    exact Finset.sum_le_sum fun J hJ => block_code_mono
      (keyOrder J (keyFinite.mem_toFinset.mp hJ)) (repOrder hx hy xy)
  have scoreBound (x : ℝ) : score x ≤ 2 * K.ncard := by
    calc
      score x ≤ ∑ _J ∈ keyFinite.toFinset, (2 : ℕ) := Finset.sum_le_sum fun J _ => block_code_bound J (rep x)
      _ = 2 * K.ncard := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), ← Set.ncard_eq_toFinset_card K keyFinite, Nat.mul_comm]
  have blockScore {b : Set ℝ} (hb : b ∈ B) {x y : ℝ} (hx : x ∈ b) (hy : y ∈ b) :
      score x = score y := by
    have same : rep x = rep y :=
      congrArg pivot ((uniqueCell (memberI hb hx) hb hx).trans (uniqueCell (memberI hb hy) hb hy).symm)
    simp only [score, same]
  have forwardCodes {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (xy : x ≤ y)
      (eq : score x = score y) (J : Set ℝ) (hJ : J ∈ K) :
      block_code J (rep x) = block_code J (rep y) := by
    have term (R : Set ℝ) (hR : R ∈ keyFinite.toFinset) :
        block_code R (rep x) ≤ block_code R (rep y) :=
      block_code_mono (keyOrder R (keyFinite.mem_toFinset.mp hR)) (repOrder hx hy xy)
    have hf := keyFinite.mem_toFinset.mpr hJ
    refine le_antisymm (term J hf) (le_of_not_gt ?_)
    intro lt
    have greater : score x < score y := Finset.sum_lt_sum term ⟨J, hf, lt⟩
    exact greater.ne eq
  have repStable {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (eq : score x = score y)
      (J : Set ℝ) (hJ : J ∈ K) : rep x ∈ J ↔ rep y ∈ J := by
    have codes : block_code J (rep x) = block_code J (rep y) := by
      rcases le_total x y with forward | reverse
      · exact forwardCodes hx hy forward eq J hJ
      · exact (forwardCodes hy hx reverse eq.symm J hJ).symm
    simp only [← block_code_one J (rep x), ← block_code_one J (rep y), codes]
  have stableOutside {x : ℝ} (hx : x ∈ I) (notOpened : cell x ∉ opened)
      (J : Set ℝ) (hJ : J ∈ F) : x ∈ J ↔ rep x ∈ J := by
    constructor
    · intro xJ
      by_contra repJ
      exact notOpened ⟨(cellSpec hx).1, J, hJ, x, (cellSpec hx).2, xJ, rep x, repMem hx, repJ⟩
    · intro repJ
      by_contra xJ
      exact notOpened ⟨(cellSpec hx).1, J, hJ, rep x, repMem hx, repJ, x, (cellSpec hx).2, xJ⟩
  let piece (i : ℕ) := {x ∈ I | score x = i}
  let indices := {i ∈ (Finset.range (2 * K.ncard + 1) : Set ℕ) | (piece i).Nonempty}
  let C := piece '' indices
  have idxSub : indices ⊆ (Finset.range (2 * K.ncard + 1) : Set ℕ) := fun _ hi => hi.1
  have finRange := (Finset.range (2 * K.ncard + 1)).finite_toSet
  have finIndices := finRange.subset idxSub
  have ind {x : ℝ} (hx : x ∈ I) : score x ∈ indices :=
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (scoreBound x)), x, hx, rfl⟩
  refine ⟨C, finIndices.image _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      C.ncard ≤ indices.ncard := Set.ncard_image_le finIndices
      _ ≤ (Finset.range (2 * K.ncard + 1) : Set ℕ).ncard := Set.ncard_le_ncard idxSub finRange
      _ = 2 * K.ncard + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]
      _ ≤ 6 * F.ncard + 1 := by omega
  · rintro _ ⟨i, hi, rfl⟩
    refine ⟨hi.2, ⟨?_⟩⟩
    rintro x ⟨hx, ex⟩ y ⟨hy, ey⟩ z hz
    have zI := interval.out hx hy hz
    exact ⟨zI, le_antisymm ((scoreOrder zI hy hz.2).trans_eq ey) (ex ▸ scoreOrder hx zI hz.1)⟩
  · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨_, hi⟩ ⟨_, hj⟩
    exact ne (congrArg piece (hi.symm.trans hj))
  · ext x
    constructor
    · rintro ⟨_, ⟨i, _, rfl⟩, hx, _⟩
      exact hx
    · intro hx
      exact Set.mem_sUnion.mpr ⟨piece (score x), ⟨score x, ind hx, rfl⟩, hx, rfl⟩
  · intro b hb
    obtain ⟨x, hx⟩ := (blocks b hb).1
    exact ⟨piece (score x), ⟨score x, ind (memberI hb hx), rfl⟩,
      fun y hy => ⟨memberI hb hy, blockScore hb hy hx⟩⟩
  · rintro _ ⟨i, _, rfl⟩
    by_cases meet : ∃ b ∈ opened, (b ∩ piece i).Nonempty
    · obtain ⟨b, hb, x, xb, hx⟩ := meet
      have bx : cell x = b := uniqueCell hx.1 hb.1 xb
      have bRep : rep x ∈ b := bx ▸ repMem hx.1
      have eq : piece i = b := by
        apply Set.Subset.antisymm
        · intro y hy
          have yRep := (repStable hx.1 hy.1 (hx.2.trans hy.2.symm) b (Or.inr hb)).mp bRep
          have by' : cell y = b := by
            by_contra ne
            exact Set.disjoint_left.mp (apart (cellSpec hy.1).1 hb.1 ne) (repMem hy.1) yRep
          exact by' ▸ (cellSpec hy.1).2
        · intro y hy
          exact ⟨memberI hb.1 hy, (blockScore hb.1 hy xb).trans hx.2⟩
      exact Or.inl (eq.symm ▸ hb)
    · right
      have unopened {x : ℝ} (hx : x ∈ piece i) : cell x ∉ opened :=
        fun op => meet ⟨cell x, op, x, (cellSpec hx.1).2, hx⟩
      intro J hJ
      by_cases hit : (piece i ∩ J).Nonempty
      · obtain ⟨x, hx, xJ⟩ := hit
        left
        intro y hy
        have xRep := (stableOutside hx.1 (unopened hx) J hJ).mp xJ
        have yRep := (repStable hx.1 hy.1 (hx.2.trans hy.2.symm) J (Or.inl hJ)).mp xRep
        exact (stableOutside hy.1 (unopened hy) J hJ).mpr yRep
      · exact Or.inr (Set.disjoint_left.mpr fun x hx xJ => hit ⟨x, hx, xJ⟩)

end Lax610153Proofs
