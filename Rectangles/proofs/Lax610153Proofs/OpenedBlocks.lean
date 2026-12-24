import Lax610153Proofs.IndexedSum

namespace Lax610153Proofs

private def crosses_end (J b : Set ℝ) (upper : Bool) : Prop :=
  ∃ x ∈ b, x ∈ J ∧ ∃ y ∈ b, y ∉ J ∧ (if upper then x < y else y < x)

private theorem one_block_at_end {B : Set (Set ℝ)} {J : Set ℝ}
    (apart : B.PairwiseDisjoint id) (blocks : ∀ b ∈ B, b.OrdConnected)
    (interval : J.OrdConnected) (upper : Bool) :
    ({b ∈ B | crosses_end J b upper} : Set (Set ℝ)).Subsingleton := by
  rintro b ⟨hb, x, xb, xJ, y, yb, yJ, xy⟩ c ⟨hc, u, uc, uJ, v, vc, vJ, uv⟩
  by_contra different
  have distinct := Set.disjoint_left.mp (apart hb hc different)
  cases upper
  · change y < x at xy
    change v < u at uv
    have yu : y < u := lt_of_not_ge (fun uy => yJ (interval.out uJ xJ ⟨uy, xy.le⟩))
    have vx : v < x := lt_of_not_ge (fun xv => vJ (interval.out xJ uJ ⟨xv, uv.le⟩))
    exact distinct
      ((blocks b hb).out yb xb ⟨le_max_left _ _, max_le xy.le vx.le⟩)
      ((blocks c hc).out vc uc ⟨le_max_right _ _, max_le yu.le uv.le⟩)
  · change x < y at xy
    change u < v at uv
    have uy : u < y := lt_of_not_ge (fun yu => yJ (interval.out xJ uJ ⟨xy.le, yu⟩))
    have xv : x < v := lt_of_not_ge (fun vx => vJ (interval.out uJ xJ ⟨uv.le, vx⟩))
    exact distinct
      ((blocks b hb).out xb yb ⟨le_max_left _ _, max_le xy.le uy.le⟩)
      ((blocks c hc).out uc vc ⟨le_max_right _ _, max_le xv.le uv.le⟩)

/-- Each tested interval can split at most two disjoint blocks, one
at each of its ends. This also applies to open ends and singleton tests. -/
theorem opened_blocks {B F : Set (Set ℝ)}
    (apart : B.PairwiseDisjoint id) (blocks : ∀ b ∈ B, b.OrdConnected)
    (finite : F.Finite) (tests : ∀ J ∈ F, J.OrdConnected) :
    let opened := {b ∈ B | ∃ J ∈ F, ∃ x ∈ b, x ∈ J ∧ ∃ y ∈ b, y ∉ J}
    opened.Finite ∧ opened.ncard ≤ 2 * F.ncard := by
  intro opened
  let keys := F ×ˢ (Set.univ : Set Bool)
  let family (p : Set ℝ × Bool) := {b ∈ B | crosses_end p.1 b p.2}
  let tagged : Set ((Set ℝ × Bool) × Set ℝ) := {z | z.1 ∈ keys ∧ z.2 ∈ family z.1}
  have keyFinite : keys.Finite := finite.prod Set.finite_univ
  have fiber (p : Set ℝ × Bool) (hp : p ∈ keys) :
      (family p).Finite ∧ (family p).ncard ≤ 1 := by
    have one : (family p).Subsingleton := one_block_at_end apart blocks (tests p.1 hp.1) p.2
    exact ⟨one.finite, (Set.ncard_le_one one.finite).mpr one⟩
  have data : tagged.Finite ∧ tagged.ncard ≤ 1 * keys.ncard := indexed_const keyFinite family 1 fiber
  have cover : opened ⊆ Prod.snd '' tagged := by
    rintro b ⟨hb, J, hJ, x, xb, xJ, y, yb, yJ⟩
    have ne : x ≠ y := fun eq => yJ (eq ▸ xJ)
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨((J, true), b), ⟨⟨hJ, Set.mem_univ _⟩, hb, x, xb, xJ, y, yb, yJ, lt⟩, rfl⟩
    · exact ⟨((J, false), b), ⟨⟨hJ, Set.mem_univ _⟩, hb, x, xb, xJ, y, yb, yJ, gt⟩, rfl⟩
  have imageFinite : (Prod.snd '' tagged).Finite := data.1.image _
  refine ⟨imageFinite.subset cover, ?_⟩
  calc
    opened.ncard ≤ (Prod.snd '' tagged).ncard := Set.ncard_le_ncard cover imageFinite
    _ ≤ tagged.ncard := Set.ncard_image_le data.1
    _ ≤ 1 * keys.ncard := data.2
    _ = 2 * F.ncard := by
      rw [one_mul, show keys = F ×ˢ (Set.univ : Set Bool) from rfl, Set.ncard_prod,
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.mul_comm]

end Lax610153Proofs
