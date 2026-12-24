import Lax610153Proofs.CornerProjection
import Lax610153Proofs.ComponentReflex
import Lax610153Proofs.SlabChain

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open scoped Classical

/-- A frontier point shares at least one coordinate with a corner. -/
theorem frontier_corner_coordinate {R : Region} (reg : IsRegion R) {p : Point}
    (hp : p ∈ frontier R) :
    (∃ c ∈ corners R, c.1.1 = p.1) ∨ (∃ c ∈ corners R, c.1.2 = p.2) := by
  have closed := region_isClosed reg
  rw [frontier, closed.closure_eq, Set.mem_sdiff] at hp
  have filled : ∃ r u, quadrant R p r u := by
    obtain ⟨f,g,W,z,hf,hg,eqR,eqp⟩ := region_grid_point reg p
    have mem : node f g z ∈ mosaic f g W := by rw [eqp, eqR]; exact hp.1
    obtain ⟨j,hj,inBox⟩ := Set.mem_iUnion₂.mp mem
    have index {v : ℤ → ℝ} (hv : StrictMono v) {a b : ℤ}
        (low : v b ≤ v a) (high : v a ≤ v (b + 1)) : b = a ∨ b = a - 1 := by
      have l := hv.le_iff_le.mp low
      have u := hv.le_iff_le.mp high
      omega
    have x := index hf inBox.1.1 inBox.1.2
    have y := index hg inBox.2.1 inBox.2.2
    have here : ∃ r u, incident z r u ∈ W := by
      rcases x with x | x <;> rcases y with y | y
      · exact ⟨true, true, (Prod.ext x y : j = incident z true true) ▸ hj⟩
      · exact ⟨true, false, (Prod.ext x y : j = incident z true false) ▸ hj⟩
      · exact ⟨false, true, (Prod.ext x y : j = incident z false true) ▸ hj⟩
      · exact ⟨false, false, (Prod.ext x y : j = incident z false false) ▸ hj⟩
    obtain ⟨r,u,inc⟩ := here
    exact ⟨r,u,eqp ▸ eqR ▸ (cell_quadrant hf hg W z r u).mpr inc⟩
  by_contra! none
  have lr (u : Bool) : quadrant R p true u ↔ quadrant R p false u := by
    by_contra diff
    obtain ⟨c,hc,eq⟩ := (corner_projection reg p).1 ⟨u,diff⟩
    exact none.1 c hc eq
  have ud (r : Bool) : quadrant R p r true ↔ quadrant R p r false := by
    by_contra diff
    obtain ⟨c,hc,eq⟩ := (corner_projection reg p).2 ⟨r,diff⟩
    exact none.2 c hc eq
  apply hp.2
  apply (interior_quadrants closed).mpr
  obtain ⟨r,u,h⟩ := filled
  intro x y
  cases r <;> cases u <;> cases x <;> cases y <;>
    have a := lr true <;> have b := lr false <;> have c := ud true <;> have d := ud false <;> tauto

/-- Pairwise coordinate-disjoint witness sets can each charge a
frontier incidence to a corner and one of its two coordinates. -/
theorem group_frontier_witness_count {ι : Type*} (B : ι → Set Point)
    {V T : Finset ι} (sub : T ⊆ V)
    (apart : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → ∀ p ∈ B i, ∀ q ∈ B j,
      p.1 ≠ q.1 ∧ p.2 ≠ q.2)
    {R : Region} (reg : IsRegion R)
    (hit : ∀ i ∈ T, ∃ p ∈ B i, p ∈ frontier R) :
    T.card ≤ 2 * sides R := by
  classical
  choose! p belongs boundary using hit
  let coord (d : Bool) (q : Point) := if d then q.1 else q.2
  have charges (i : ι) (hi : i ∈ T) :
      ∃ a : (Point × Bool) × Bool, a.1 ∈ corners R ∧ coord a.2 a.1.1 = coord a.2 (p i) := by
    rcases frontier_corner_coordinate reg (boundary i hi) with ⟨c,hc,eq⟩ | ⟨c,hc,eq⟩
    · exact ⟨(c,true),hc,eq⟩
    · exact ⟨(c,false),hc,eq⟩
  choose! charge corner reads using charges
  let C := (corners_finite reg).toFinset
  have count : T.card ≤ (C ×ˢ (Finset.univ : Finset Bool)).card := by
    refine Finset.card_le_card_of_injOn charge ?_ ?_
    · intro i hi
      exact Finset.mem_product.mpr ⟨(corners_finite reg).mem_toFinset.mpr (corner i hi), Finset.mem_univ _⟩
    · intro i hi j hj eq
      by_contra ne
      have coords := apart i (sub hi) j (sub hj) ne (p i) (belongs i hi) (p j) (belongs j hj)
      have same := (reads i hi).symm.trans (show coord (charge i).2 (charge i).1.1 =
        coord (charge i).2 (p j) by rw [eq]; exact reads j hj)
      cases h : (charge i).2 with
      | false => exact coords.2 (by simpa [coord,h] using same)
      | true => exact coords.1 (by simpa [coord,h] using same)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.mul_comm] at count
  simpa only [C, sides, Set.ncard_eq_toFinset_card _ (corners_finite reg)] using count

end Lax610153Proofs
