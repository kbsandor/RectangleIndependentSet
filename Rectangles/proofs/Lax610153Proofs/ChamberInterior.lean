import Lax610153.PlaneNet
import Lax610153Proofs.CellLinked

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid Lax610153.PlaneNet
open Lax610153.Ranking

private theorem adjacent_east_box {f g : ℤ → ℝ} (hf : StrictMono f) (a : Site) :
    ∃ B : Box ℝ, boxSet B = boxSet (square f g a) ∪ boxSet (square f g (east a)) := by
  refine ⟨⟨⟨f a.1, f (a.1+1+1)⟩, ⟨g a.2, g (a.2+1)⟩⟩, ?_⟩
  change Set.Icc (f a.1) (f (a.1+1+1)) ×ˢ Set.Icc (g a.2) (g (a.2+1)) =
    (Set.Icc (f a.1) (f (a.1+1)) ×ˢ Set.Icc (g a.2) (g (a.2+1))) ∪
    (Set.Icc (f (a.1+1)) (f (a.1+1+1)) ×ˢ Set.Icc (g a.2) (g (a.2+1)))
  rw [← Set.union_prod, Set.Icc_union_Icc_eq_Icc (hf.monotone (by omega))
    (hf.monotone (by omega))]

private theorem adjacent_north_box {f g : ℤ → ℝ} (hg : StrictMono g) (a : Site) :
    ∃ B : Box ℝ, boxSet B = boxSet (square f g a) ∪ boxSet (square f g (north a)) := by
  refine ⟨⟨⟨f a.1, f (a.1+1)⟩, ⟨g a.2, g (a.2+1+1)⟩⟩, ?_⟩
  change Set.Icc (f a.1) (f (a.1+1)) ×ˢ Set.Icc (g a.2) (g (a.2+1+1)) =
    (Set.Icc (f a.1) (f (a.1+1)) ×ˢ Set.Icc (g a.2) (g (a.2+1))) ∪
    (Set.Icc (f a.1) (f (a.1+1)) ×ˢ Set.Icc (g (a.2+1)) (g (a.2+1+1)))
  rw [← Set.prod_union, Set.Icc_union_Icc_eq_Icc (hg.monotone (by omega))
    (hg.monotone (by omega))]

private theorem adjacent_box {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p q : Site} (adj : neighbor p q) :
    ∃ B : Box ℝ, boxSet B = boxSet (square f g p) ∪ boxSet (square f g q) := by
  rcases adj with rfl | rfl | back | back
  · exact adjacent_east_box hf p
  · exact adjacent_north_box hg p
  · subst p
    rw [Set.union_comm]
    exact adjacent_east_box hf q
  · subst p
    rw [Set.union_comm]
    exact adjacent_north_box hg q

private theorem box_interior_preconnected (B : Box ℝ) :
    IsPreconnected (interior (boxSet B)) := by
  rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
  exact isPreconnected_Ioo.prod isPreconnected_Ioo

/-- Every chamber has preconnected interior. Consecutive cells in a chamber
path lie in the interior of their common two-cell rectangle. -/
theorem chamber_connected {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {C : Finset Site} {H : Net} (face : chamber H C) : IsPreconnected (interior (mosaic f g C)) := by
  obtain ⟨p, hp⟩ := face.1
  obtain ⟨z, hz⟩ := box_open_nonempty (proper_square hf hg p)
  let U := interior (mosaic f g C)
  let K := connectedComponentIn U z
  have cell_in {a : Site} (ha : a ∈ C) : boxSet (square f g a) ⊆ mosaic f g C :=
    fun y hy => Set.mem_iUnion₂.mpr ⟨a,ha,hy⟩
  have start : interior (boxSet (square f g p)) ⊆ K :=
    (box_interior_preconnected _).subset_connectedComponentIn hz (interior_mono (cell_in hp))
  have step {a b : Site} (ha : a ∈ C) (hb : b ∈ C) (adj : neighbor a b)
      (reached : interior (boxSet (square f g a)) ⊆ K) :
      interior (boxSet (square f g b)) ⊆ K := by
    obtain ⟨B, eq⟩ := adjacent_box hf hg adj
    have box_in : interior (boxSet B) ⊆ U := interior_mono
      (eq.symm ▸ Set.union_subset (cell_in ha) (cell_in hb))
    have intoBoxA : interior (boxSet (square f g a)) ⊆ interior (boxSet B) :=
      interior_mono (eq.symm ▸ Set.subset_union_left)
    have intoBoxB : interior (boxSet (square f g b)) ⊆ interior (boxSet B) :=
      interior_mono (eq.symm ▸ Set.subset_union_right)
    obtain ⟨y, hy⟩ := box_open_nonempty (proper_square hf hg a)
    have same : K = connectedComponentIn U y := connectedComponentIn_eq (reached hy)
    rw [same]
    exact intoBoxB.trans ((box_interior_preconnected B).subset_connectedComponentIn
      (intoBoxA hy) box_in)
  have reached {q : Site} (path : Relation.ReflTransGen (uncut H) p q) :
      q ∈ C ∧ interior (boxSet (square f g q)) ⊆ K := by
    induction path with
    | refl => exact ⟨hp,start⟩
    | @tail a b _ edge ih =>
      have hb := face.2.2 a ih.1 b edge
      exact ⟨hb,step ih.1 hb edge.1 ih.2⟩
  refine isPreconnected_connectedComponentIn.subset_closure
    (connectedComponentIn_subset U z) ?_
  intro y hy
  obtain ⟨q, hq, inCell⟩ := Set.mem_iUnion₂.mp (interior_subset hy)
  have intoK := (reached (face.2.1 p hp q hq)).2
  have inClosure : y ∈ closure (interior (boxSet (square f g q))) :=
    (box_regular (proper_square hf hg q)).symm ▸ inCell
  exact closure_mono intoK inClosure

/-- Disjoint cell sets have mosaics with disjoint interiors. -/
theorem chamber_apart {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {C D : Finset Site} (dis : Disjoint C D) :
    Disjoint (interior (mosaic f g C)) (interior (mosaic f g D)) := by
  refine Set.disjoint_left.mpr fun z hc hd => ?_
  obtain ⟨p, hp, hit⟩ := Set.mem_iUnion₂.mp (interior_subset hc)
  exact Finset.disjoint_left.mp dis hp (incident_occupied hf hg hd hit)

end Lax610153Proofs
