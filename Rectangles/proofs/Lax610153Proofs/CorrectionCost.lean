import Lax610153Proofs.PrefixCorrection
import Lax610153Proofs.CellLinked
import Lax610153Proofs.CornerSupport

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open scoped Classical

/-- The grid of the four supporting lines has at most eight corner incidences. -/
theorem box_sides_le_eight (H : Box ℝ) : sides (boxSet H) ≤ 8 := by
  let X : Finset ℝ := {H.x.lo,H.x.hi}
  let Y : Finset ℝ := {H.y.lo,H.y.hi}
  have xSize : X.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have ySize : Y.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  let R (_ : Fin 1) := H
  have xy : sides (boxSet H) ≤ X.card * Y.card * 2 := by
    have eq : (⋃ i, boxSet (R i)) = boxSet H := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        exact hi
      · exact fun _ h => Set.mem_iUnion.mpr ⟨0, h⟩
    rw [← eq]
    exact grid_bound R X Y (fun _ => by simp [R,X]) (fun _ => by simp [R,Y])
  exact xy.trans (Nat.mul_le_mul_right 2 (Nat.mul_le_mul xSize ySize))

/-- A quadrant in a finite union of proper boxes belongs to at least one
of the boxes locally. -/
theorem quadrant_boxes_iff {ι : Type*} (W : Finset ι) (H : ι → Box ℝ)
    (reg : ∀ i ∈ W, proper (H i)) {p : Point} {r u : Bool} :
    quadrant (⋃ i ∈ W, boxSet (H i)) p r u ↔ ∃ i ∈ W, quadrant (boxSet (H i)) p r u := by
  induction W using Finset.induction_on with
  | empty =>
    constructor
    · rintro ⟨d, dpos, all⟩
      obtain ⟨x, x0, xd⟩ := exists_between dpos
      obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (all x ⟨x0,xd⟩ x ⟨x0,xd⟩)
      exact (Finset.notMem_empty i hi).elim
    · rintro ⟨i, hi, _⟩
      exact (Finset.notMem_empty i hi).elim
  | @insert i W fresh ih =>
    have rest (j : ι) (hj : j ∈ W) := reg j (Finset.mem_insert_of_mem hj)
    have head : IsRegion (boxSet (H i)) := by
      simpa using finite_boxes {i} H (fun _ hj =>
        reg _ (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hj))))
    rw [Finset.set_biUnion_insert, quadrant_union_iff head (finite_boxes W H rest), ih rest]
    constructor
    · rintro (q | ⟨j,hj,q⟩)
      · exact ⟨i, Finset.mem_insert_self _ _, q⟩
      · exact ⟨j, Finset.mem_insert_of_mem hj, q⟩
    · rintro ⟨j,hj,q⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inl q
      · exact Or.inr ⟨j,hj,q⟩

/-- Only the neighborhoods requiring an edit contribute their supporting
coordinates to a corrected prefix. -/
theorem correction_cost {ι : Type} [DecidableEq ι] {H : ι → Box ℝ}
    {V T E : Finset ι} {B : Region} (reg : IsRegion B) (sub : T ⊆ V)
    (properH : ∀ i ∈ V, proper (H i))
    (apart : (V : Set ι).PairwiseDisjoint (fun i => boxSet (H i)))
    (unchanged : ∀ i ∈ V, i ∉ E →
      (i ∈ T → boxSet (H i) ⊆ B) ∧ (i ∉ T → Disjoint (boxSet (H i)) B)) :
    let R := corrected V (fun i => boxSet (H i)) B T
    IsRegion R ∧ sides R ≤ 2*(sides B + 8*E.card)^2 := by
  dsimp only
  let A := added_neighborhoods T (fun i => boxSet (H i)) B
  let D := removed_neighborhoods V T (fun i => boxSet (H i)) B
  let I := A ∪ D
  let U := ⋃ i ∈ A, boxSet (H i)
  let M := ⋃ i ∈ D, boxSet (H i)
  have addIn (i : ι) (hi : i ∈ A) : i ∈ V := sub (Finset.mem_filter.mp hi).1
  have remIn (i : ι) (hi : i ∈ D) : i ∈ V := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1
  have touches (i : ι) (hi : i ∈ I) : i ∈ E := by
    by_contra outside
    rcases Finset.mem_union.mp hi with added | removed
    · obtain ⟨inT, changeNeeded⟩ := Finset.mem_filter.mp added
      exact changeNeeded ((unchanged i (addIn i added) outside).1 inT)
    · obtain ⟨late, changeNeeded⟩ := Finset.mem_filter.mp removed
      exact changeNeeded ((unchanged i (remIn i removed) outside).2 (Finset.mem_sdiff.mp late).2)
  have addProper (i : ι) (hi : i ∈ A) := properH i (addIn i hi)
  have remProper (i : ι) (hi : i ∈ D) := properH i (remIn i hi)
  have addRegion : IsRegion U := finite_boxes A H addProper
  have remRegion : IsRegion M := finite_boxes D H remProper
  have slabRegion := region_slab reg remRegion
  rw [corrected_changed_neighborhoods sub apart]
  change IsRegion (U ∪ closure (B \ M)) ∧ sides (U ∪ closure (B \ M)) ≤ 2*(sides B + 8*E.card)^2
  refine ⟨region_union addRegion slabRegion, ?_⟩
  let someIndex : ι ↪ Option ι := ⟨Option.some, fun _ _ eq => Option.some.inj eq⟩
  let F := insert none (I.map someIndex)
  let R : Option ι → Region
    | none => B
    | some i => boxSet (H i)
  have optionMem (i : ι) (hi : i ∈ I) : some i ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
  have regions (j : Option ι) (hj : j ∈ F) : IsRegion (R j) := by
    rcases j with _ | i
    · exact reg
    · have mapped := (Finset.mem_insert.mp hj).resolve_left (Option.some_ne_none i)
      obtain ⟨k, hk, eq⟩ := Finset.mem_map.mp mapped
      have same : k = i := Option.some.inj eq
      subst k
      have pr := (Finset.mem_union.mp hk).elim (addProper i) (remProper i)
      change IsRegion (boxSet (H i))
      simpa using finite_boxes {i} H (fun _ hz => (Finset.mem_singleton.mp hz).symm ▸ pr)
  have bound : sides (U ∪ closure (B \ M)) ≤ 2*(∑ j ∈ F, sides (R j))^2 := by
    apply corner_grid_bound F R regions
    intro p r u r' u' agree
    have stay : quadrant B p r u ↔ quadrant B p r' u' := agree none (Finset.mem_insert_self _ _)
    have boxes (i : ι) (hi : i ∈ I) : quadrant (boxSet (H i)) p r u ↔
        quadrant (boxSet (H i)) p r' u' := agree (some i) (optionMem i hi)
    have any (J : Finset ι) (subJ : J ⊆ I) :
        (∃ i ∈ J, quadrant (boxSet (H i)) p r u) ↔ ∃ i ∈ J, quadrant (boxSet (H i)) p r' u' := by
      constructor <;> rintro ⟨i,hi,loc⟩
      · exact ⟨i,hi,(boxes i (subJ hi)).mp loc⟩
      · exact ⟨i,hi,(boxes i (subJ hi)).mpr loc⟩
    have eqA : quadrant U p r u ↔ quadrant U p r' u' :=
      (quadrant_boxes_iff A H addProper).trans
        ((any A (fun _ h => Finset.mem_union_left _ h)).trans (quadrant_boxes_iff A H addProper).symm)
    have eqD : quadrant M p r u ↔ quadrant M p r' u' :=
      (quadrant_boxes_iff D H remProper).trans
        ((any D (fun _ h => Finset.mem_union_right _ h)).trans (quadrant_boxes_iff D H remProper).symm)
    simp only [quadrant_union_iff addRegion slabRegion, quadrant_slab_iff reg remRegion]
    exact or_congr eqA (and_congr stay (not_congr eqD))
  have noneFree : none ∉ I.map someIndex := by
    intro h
    obtain ⟨i, _, eq⟩ := Finset.mem_map.mp h
    exact Option.some_ne_none i eq
  have sum : (∑ j ∈ F, sides (R j)) ≤ sides B + 8*E.card := by
    change (∑ j ∈ insert none (I.map someIndex), sides (R j)) ≤ _
    rw [Finset.sum_insert noneFree, Finset.sum_map]
    refine Nat.add_le_add_left ?_ _
    calc
      _ ≤ ∑ i ∈ I, 8 := Finset.sum_le_sum (fun i _ => box_sides_le_eight (H i))
      _ = 8*I.card := by simp [Nat.mul_comm]
      _ ≤ 8*E.card := Nat.mul_le_mul_left 8 (Finset.card_le_card touches)
  exact bound.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left sum 2))

end Lax610153Proofs
