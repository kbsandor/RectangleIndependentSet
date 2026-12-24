import Lax610153Proofs.GroupEdge
import Lax610153Proofs.MosaicContact
import Lax610153Proofs.SharedGrid

/-!
# Connected interiors of tile groups
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.PlanarBags Lax610153.Spines Lax610153.CellGrid

private theorem neighboring_box {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p q : Site} (side : neighbor p q) :
    ∃ B : Box ℝ, boxSet B = boxSet (square f g p) ∪ boxSet (square f g q) := by
  have eastBox (a : Site) :
      ∃ B : Box ℝ, boxSet B = boxSet (square f g a) ∪ boxSet (square f g (east a)) := by
    refine ⟨⟨⟨f a.1, f (a.1+1+1)⟩, ⟨g a.2, g (a.2+1)⟩⟩, ?_⟩
    change Set.Icc (f a.1) (f (a.1+1+1)) ×ˢ Set.Icc (g a.2) (g (a.2+1)) =
      (Set.Icc (f a.1) (f (a.1+1)) ×ˢ Set.Icc (g a.2) (g (a.2+1))) ∪
      (Set.Icc (f (a.1+1)) (f (a.1+1+1)) ×ˢ Set.Icc (g a.2) (g (a.2+1)))
    rw [← Set.union_prod, Set.Icc_union_Icc_eq_Icc (hf.monotone (by omega))
      (hf.monotone (by omega))]
  have northBox (a : Site) :
      ∃ B : Box ℝ, boxSet B = boxSet (square f g a) ∪ boxSet (square f g (north a)) := by
    refine ⟨⟨⟨f a.1, f (a.1+1)⟩, ⟨g a.2, g (a.2+1+1)⟩⟩, ?_⟩
    change Set.Icc (f a.1) (f (a.1+1)) ×ˢ Set.Icc (g a.2) (g (a.2+1+1)) =
      (Set.Icc (f a.1) (f (a.1+1)) ×ˢ Set.Icc (g a.2) (g (a.2+1))) ∪
      (Set.Icc (f a.1) (f (a.1+1)) ×ˢ Set.Icc (g (a.2+1)) (g (a.2+1+1)))
    rw [← Set.prod_union, Set.Icc_union_Icc_eq_Icc (hg.monotone (by omega))
      (hg.monotone (by omega))]
  rcases side with rfl | rfl | eq | eq
  · exact eastBox _
  · exact northBox _
  · subst p
    rw [Set.union_comm]
    exact eastBox _
  · subst p
    rw [Set.union_comm]
    exact northBox _

/-- Neighboring grid cells in two adjacent tiles give a full open rectangle
joining their interiors. Propagating through a graph walk places all tile
interiors in a single component. Regularity then covers the remaining points
of the group's interior. -/
theorem group_interior_connected {V : Finset Region} {B : Box ℝ} (size : proper B)
    (reg : ∀ T ∈ V, IsRegion T ∧ IsConnected (interior T))
    (apart : (V : Set Region).PairwiseDisjoint interior) (A : Finset ↥V)
    (connected : ((tileGraph V).induce {a : ↥V | a ∈ A}).Connected) :
    IsConnected (interior (⋃ a ∈ A, a.val)) := by
  obtain ⟨f, g, _, _, W, hf, hg, _, _, _, tileEq⟩ :=
    shared_grid V size (fun T hT => (reg T hT).1)
  let I := interior (⋃ a ∈ A, a.val)
  let G := (tileGraph V).induce {a : ↥V | a ∈ A}
  obtain ⟨a₀, all⟩ := G.connected_iff_exists_forall_reachable.mp connected
  obtain ⟨z, hz⟩ := (reg a₀.val.val a₀.val.property).2.nonempty
  have sub (a : ↥{a : ↥V | a ∈ A}) : a.val.val ⊆ ⋃ b ∈ A, b.val :=
    fun _ hy => Set.mem_iUnion₂.mpr ⟨a.val, a.property, hy⟩
  let C := connectedComponentIn I z
  have start : interior a₀.val.val ⊆ C :=
    (reg a₀.val.val a₀.val.property).2.isPreconnected.subset_connectedComponentIn hz
      (interior_mono (sub a₀))
  have step {a b : ↥{a : ↥V | a ∈ A}} (adj : G.Adj a b)
      (reached : interior a.val.val ⊆ C) : interior b.val.val ⊆ C := by
    have edge : (tileGraph V).Adj a.val b.val := adj
    obtain ⟨ne, e, contact⟩ := edge
    have separate := apart a.val.property b.val.property (fun eq => ne (Subtype.ext eq))
    have tilesA := tileEq a.val.val a.val.property
    have tilesB := tileEq b.val.val b.val.property
    rw [tilesA, tilesB] at separate contact
    obtain ⟨p, hp, q, hq, side⟩ := mosaic_contact hf hg _ _ separate e contact
    obtain ⟨D, D_eq⟩ := neighboring_box hf hg side
    have toA : boxSet (square f g p) ⊆ a.val.val := by
      rw [tilesA]
      exact fun _ h => Set.mem_iUnion₂.mpr ⟨p, hp, h⟩
    have toB : boxSet (square f g q) ⊆ b.val.val := by
      rw [tilesB]
      exact fun _ h => Set.mem_iUnion₂.mpr ⟨q, hq, h⟩
    have innerD : interior (boxSet D) ⊆ I := by
      rw [D_eq]
      exact interior_mono (Set.union_subset (toA.trans (sub a)) (toB.trans (sub b)))
    have fromP : interior (boxSet (square f g p)) ⊆ interior (boxSet D) := by
      rw [D_eq]
      exact interior_mono Set.subset_union_left
    have fromQ : interior (boxSet (square f g q)) ⊆ interior (boxSet D) := by
      rw [D_eq]
      exact interior_mono Set.subset_union_right
    have connD : IsPreconnected (interior (boxSet D)) := by
      rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
      exact isPreconnected_Ioo.prod isPreconnected_Ioo
    obtain ⟨x, hx⟩ := box_open_nonempty (proper_square hf hg p)
    obtain ⟨y, hy⟩ := box_open_nonempty (proper_square hf hg q)
    have xC := reached (interior_mono toA hx)
    have D_C : interior (boxSet D) ⊆ C := by
      rw [show C = connectedComponentIn I x from connectedComponentIn_eq xC]
      exact connD.subset_connectedComponentIn (fromP hx) innerD
    have yC := D_C (fromQ hy)
    rw [show C = connectedComponentIn I y from connectedComponentIn_eq yC]
    exact (reg b.val.val b.val.property).2.isPreconnected.subset_connectedComponentIn
      (interior_mono toB hy) (interior_mono (sub b))
  have interiors (b : ↥{a : ↥V | a ∈ A}) : interior b.val.val ⊆ C := by
    have walk : Relation.ReflTransGen G.Adj a₀ b := by
      rw [← G.reachable_eq_reflTransGen]
      exact all b
    induction walk with
    | refl => exact start
    | tail _ edge ih => exact step edge ih
  refine ⟨⟨z, interior_mono (sub a₀) hz⟩,
    isPreconnected_connectedComponentIn.subset_closure (connectedComponentIn_subset I z) ?_⟩
  intro x hx
  obtain ⟨a, ha, hit⟩ := Set.mem_iUnion₂.mp (interior_subset hx)
  exact closure_mono (interiors ⟨a, ha⟩)
    ((region_closure_interior (reg _ a.property).1).symm ▸ hit)

end Lax610153Proofs
