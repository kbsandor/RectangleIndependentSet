import Lax610153.Groups
import Lax610153Proofs.CornerSum
import Lax610153Proofs.MixedResults

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Sectors Lax610153.Mixed

/-- A finite set paired with every element of a finite type has the product cardinality. -/
theorem product_count {α β : Type} [Fintype β] {A : Set α} (f : A.Finite) :
    (A ×ˢ (Set.univ : Set β)).ncard = A.ncard * Fintype.card β := by
  classical
  have pairs : ((f.toFinset ×ˢ (Finset.univ : Finset β) : Finset (α × β)) : Set (α × β)) =
      A ×ˢ (Set.univ : Set β) := by
    rw [Finset.coe_product, f.coe_toFinset, Finset.coe_univ]
  rw [← pairs, Set.ncard_coe_finset, Finset.card_product,
    ← Set.ncard_eq_toFinset_card A f, Finset.card_univ]

/-- The cardinality of a union of three pairwise disjoint injective images. -/
theorem incidence_count {α β γ δ : Type} {T : Set δ} {X : Set α} {Y : Set β} {Z : Set γ}
    (fx : X.Finite) (fy : Y.Finite) (fz : Z.Finite) (x : α → δ) (y : β → δ) (z : γ → δ)
    (ix : Set.InjOn x X) (iy : Set.InjOn y Y) (iz : Set.InjOn z Z)
    (xy : Disjoint (x '' X) (y '' Y)) (xz : Disjoint (x '' X) (z '' Z))
    (yz : Disjoint (y '' Y) (z '' Z)) (all : T = x '' X ∪ y '' Y ∪ z '' Z) :
    T.ncard = X.ncard + Y.ncard + Z.ncard := by
  have dxz : Disjoint (x '' X ∪ y '' Y) (z '' Z) := Set.disjoint_union_left.mpr ⟨xz, yz⟩
  rw [all, Set.ncard_union_eq dxz ((fx.image x).union (fy.image y)) (fz.image z),
    Set.ncard_union_eq xy (fx.image x) (fy.image y), ix.ncard_image, iy.ncard_image, iz.ncard_image]

/-- At a tile with two label changes each mixed corner has a unique other mixed corner. -/
theorem two_dirs (L : Labels) (hd : mixed L = 2) {a : Dir} (ha : MixedAt L a) :
    ∃! b, MixedAt L b ∧ a ≠ b := by
  obtain ⟨p, q, hpq, corners, _⟩ := two_changes hd
  rcases (corners a).mp ha with rfl | rfl
  · refine ⟨q, ⟨(corners q).mpr (Or.inr rfl), hpq⟩, ?_⟩
    intro b hb
    exact ((corners b).mp hb.1).resolve_left (Ne.symm hb.2)
  · refine ⟨p, ⟨(corners p).mpr (Or.inl rfl), Ne.symm hpq⟩, ?_⟩
    intro b hb
    exact ((corners b).mp hb.1).resolve_right (Ne.symm hb.2)

end Lax610153Proofs
