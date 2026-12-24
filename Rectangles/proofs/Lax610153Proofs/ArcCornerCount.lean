import Lax610153.BoundaryRays
import Lax610153Proofs.PartitionCost

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.BoundaryRays
open scoped BigOperators

private noncomputable def arcVertexSet (l : ℕ) (x : ℕ → Point) : Finset Point := by
  classical
  exact (Finset.range (l+1)).image x

private theorem arc_vertex_mem {l : ℕ} {x : ℕ → Point} {p : Point} :
    p ∈ arcVertexSet l x ↔ p ∈ vertices l x := by
  classical
  simp [arcVertexSet,vertices]

private theorem arc_vertex_card (l : ℕ) (x : ℕ → Point) :
    (arcVertexSet l x).card ≤ l+1 := by
  classical
  exact Finset.card_image_le.trans (Finset.card_range _).le

/-- Charge each lost time to a removed old corner and each new incidence
to a vertex of the cutting arc. -/
theorem arc_corner_balance {C P O : Region} {l : ℕ} {x : ℕ → Point}
    (reg : IsRegion C) (old : IsRegion P)
    (corn : ∀ z ∈ corners C, z.1 ∈ vertices l x ∨ (z ∈ corners P ∧ z.1 ∈ O))
    (t : Point → ℝ) (lost : Finset ℝ) (loss : ℕ) (many : loss ≤ 16 * lost.card)
    (gone : ∀ u ∈ lost, ∃ z ∈ corners P, t z.1 = u ∧ z.1 ∉ O) :
    16 * sides C + loss ≤ 16 * sides P + 32 * (l+1) := by
  classical
  let finC := corners_finite reg
  let finP := corners_finite old
  let E := finP.toFinset
  let keep := E.filter (fun z => z.1 ∈ O)
  let removed := E.filter (fun z => z.1 ∉ O)
  let arcSlots := arcVertexSet l x ×ˢ (Finset.univ : Finset Bool)
  have keptOrNew : finC.toFinset ⊆ arcSlots ∪ keep := by
    intro z hz
    rcases corn z (finC.mem_toFinset.mp hz) with new | inherited
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨arc_vertex_mem.mpr new,Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨finP.mem_toFinset.mpr inherited.1,inherited.2⟩)
  have newSize : arcSlots.card ≤ 2 * (l+1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (arc_vertex_card l x)
  have sideC : sides C ≤ 2 * (l+1) + keep.card := by
    rw [sides, Set.ncard_eq_toFinset_card _ finC]
    exact (Finset.card_le_card keptOrNew).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right newSize _))
  have lostCovered : lost ⊆ removed.image (t ∘ Prod.fst) := by
    intro u hu
    obtain ⟨z, zCorner, zTime, zOutside⟩ := gone u hu
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr
      ⟨finP.mem_toFinset.mpr zCorner,zOutside⟩,zTime⟩
  have lostSize : lost.card ≤ removed.card :=
    (Finset.card_le_card lostCovered).trans Finset.card_image_le
  have split : keep.card + removed.card = sides P := by
    rw [sides, Set.ncard_eq_toFinset_card _ finP]
    exact Finset.card_filter_add_card_filter_not ..
  omega

theorem arc_corner_count {C P O : Region} {l : ℕ} {x : ℕ → Point}
    (reg : IsRegion C) (old : IsRegion P)
    (corn : ∀ z ∈ corners C, z.1 ∈ vertices l x ∨ (z ∈ corners P ∧ z.1 ∈ O))
    (t : Point → ℝ) (lost : Finset ℝ) (many : sides P ≤ 16 * lost.card)
    (gone : ∀ u ∈ lost, ∃ z ∈ corners P, t z.1 = u ∧ z.1 ∉ O) :
    16 * sides C + sides P ≤ 16 * sides P + 32 * (l+1) :=
  arc_corner_balance reg old corn t lost (sides P) many gone

/-- Every child corner uses a coordinate of the old corners or of the
arc vertices. The quadrant count bounds the total across all children. -/
theorem arc_partition_cost {P : Region} (reg : IsRegion P) (J : Finset Region)
    (regJ : ∀ C ∈ J, IsRegion C) (apart : (J : Set Region).PairwiseDisjoint interior)
    {l : ℕ} {x : ℕ → Point}
    (corn : ∀ C ∈ J, ∀ z ∈ corners C, z.1 ∈ vertices l x ∨ z ∈ corners P) :
    (∑ C ∈ J, sides C) ≤ 4 * (sides P + (l+1)) * (sides P + (l+1)) := by
  classical
  let finP := corners_finite reg
  let E := finP.toFinset
  let nodes := E.image Prod.fst ∪ arcVertexSet l x
  let X := nodes.image Prod.fst
  let Y := nodes.image Prod.snd
  have nodesSize : nodes.card ≤ sides P + (l+1) := by
    have oldSize : E.card = sides P := (Set.ncard_eq_toFinset_card _ finP).symm
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans oldSize.le) (arc_vertex_card l x))
  have supports : ∀ C ∈ J, ∀ z ∈ corners C, z.1.1 ∈ X ∧ z.1.2 ∈ Y := by
    intro C hC z hz
    have member : z.1 ∈ nodes := by
      rcases corn C hC z hz with fresh | old
      · exact Finset.mem_union_right _ (arc_vertex_mem.mpr fresh)
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (finP.mem_toFinset.mpr old))
    exact ⟨Finset.mem_image_of_mem _ member,Finset.mem_image_of_mem _ member⟩
  exact (partition_cost_quadrants J regJ apart X Y supports).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Finset.card_image_le.trans nodesSize))
      (Finset.card_image_le.trans nodesSize))

end Lax610153Proofs
