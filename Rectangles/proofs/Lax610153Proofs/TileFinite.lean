import Lax610153.Tiling
import Lax610153Proofs.BoxOverlap
import Mathlib.Data.Finite.Prod

namespace Lax610153Proofs
open Lax610153.Tiling Lax610153.Extensions Lax610153.Spines
open Lax610153.Regions Lax610153.Definitions Lax610153.Ranking

private def coordinates (R : Box ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((R.x.lo, R.x.hi), (R.y.lo, R.y.hi))

private theorem coordinates_injective : Function.Injective coordinates := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨e, f⟩, ⟨g, h⟩⟩ heq
  simp only [coordinates, Prod.mk.injEq] at heq
  rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  rfl

private theorem vertical_rim {R : Box ℝ} (hR : proper R) {x y : ℝ}
    (hx : x = R.x.lo ∨ x = R.x.hi) (hy : y ∈ Set.Icc R.y.lo R.y.hi) :
    (x, y) ∈ rim R := by
  rcases hx with rfl | rfl
  · exact ⟨⟨⟨le_rfl, hR.1.le⟩, hy⟩, fun h => lt_irrefl _ h.1.1⟩
  · exact ⟨⟨⟨hR.1.le, le_rfl⟩, hy⟩, fun h => lt_irrefl _ h.1.2⟩

private theorem horizontal_rim {R : Box ℝ} (hR : proper R) {x y : ℝ}
    (hx : x ∈ Set.Icc R.x.lo R.x.hi) (hy : y = R.y.lo ∨ y = R.y.hi) :
    (x, y) ∈ rim R := by
  rcases hy with rfl | rfl
  · exact ⟨⟨hx, ⟨le_rfl, hR.2.le⟩⟩, fun h => lt_irrefl _ h.2.1⟩
  · exact ⟨⟨hx, ⟨hR.2.le, le_rfl⟩⟩, fun h => lt_irrefl _ h.2.2⟩

private theorem vertical_outside {B R S : Box ℝ} {W : Region} (hR : Tile B W R) (hS : Tile B W S)
    {x y : ℝ} (hx : x = R.x.lo ∨ x = R.x.hi) (hyR : y ∈ Set.Ioo R.y.lo R.y.hi)
    (hyS : y ∈ Set.Ioo S.y.lo S.y.hi) : x ∉ Set.Ioo S.x.lo S.x.hi := by
  intro hxS
  exact Set.disjoint_left.mp hS.empty (show (x, y) ∈ openBox S from ⟨hxS, hyS⟩)
    (hR.sides (vertical_rim hR.size hx (Set.Ioo_subset_Icc_self hyR)))

private theorem horizontal_outside {B R S : Box ℝ} {W : Region}
    (hR : Tile B W R) (hS : Tile B W S) {x y : ℝ}
    (hxR : x ∈ Set.Ioo R.x.lo R.x.hi) (hxS : x ∈ Set.Ioo S.x.lo S.x.hi)
    (hy : y = R.y.lo ∨ y = R.y.hi) : y ∉ Set.Ioo S.y.lo S.y.hi := by
  intro hyS
  exact Set.disjoint_left.mp hS.empty (show (x, y) ∈ openBox S from ⟨hxS, hyS⟩)
    (hR.sides (horizontal_rim hR.size (Set.Ioo_subset_Icc_self hxR) hy))

/-- If two tile interiors overlap, their sides force both coordinate intervals to agree. -/
theorem tiles_disjoint (B : Box ℝ) (W : Region) : {R | Tile B W R}.PairwiseDisjoint openBox := by
  intro R hR S hS hne
  refine Set.disjoint_left.mpr ?_
  intro p hpR hpS
  have hx := framed_interval_unique hpR.1 hpS.1
    (vertical_outside hR hS (Or.inl rfl) hpR.2 hpS.2)
    (vertical_outside hR hS (Or.inr rfl) hpR.2 hpS.2)
    (vertical_outside hS hR (Or.inl rfl) hpS.2 hpR.2)
    (vertical_outside hS hR (Or.inr rfl) hpS.2 hpR.2)
  have hy := framed_interval_unique hpR.2 hpS.2
    (horizontal_outside hR hS hpR.1 hpS.1 (Or.inl rfl))
    (horizontal_outside hR hS hpR.1 hpS.1 (Or.inr rfl))
    (horizontal_outside hS hR hpS.1 hpR.1 (Or.inl rfl))
    (horizontal_outside hS hR hpS.1 hpR.1 (Or.inr rfl))
  exact hne (coordinates_injective (Prod.ext (Prod.ext hx.1 hx.2) (Prod.ext hy.1 hy.2)))

/-- Each tile side has a supporting coordinate in the finite wall levels. -/
theorem tiles_finite (B : Box ℝ) {W : Region} {X Y : Set ℝ} (hx : X.Finite) (hy : Y.Finite)
    (hg : ∀ p ∈ W, p.1 ∈ X ∨ p.2 ∈ Y) : {R | Tile B W R}.Finite := by
  have hcoordinates : ((X ×ˢ X) ×ˢ (Y ×ˢ Y)).Finite := (hx.prod hx).prod (hy.prod hy)
  refine (hcoordinates.preimage coordinates_injective.injOn).subset ?_
  intro R hR
  have hvertical {x : ℝ} (hside : x = R.x.lo ∨ x = R.x.hi) : x ∈ X :=
    level_of_side hy hR.size.2 fun t ht => hg (x, t) (hR.sides (vertical_rim hR.size hside ht))
  have hhorizontal {y : ℝ} (hside : y = R.y.lo ∨ y = R.y.hi) : y ∈ Y :=
    level_of_side hx hR.size.1 fun t ht =>
      (hg (t, y) (hR.sides (horizontal_rim hR.size ht hside))).symm
  exact ⟨⟨hvertical (Or.inl rfl), hvertical (Or.inr rfl)⟩,
    ⟨hhorizontal (Or.inl rfl), hhorizontal (Or.inr rfl)⟩⟩

end Lax610153Proofs
