import Lax610153.GridNetwork
import Lax610153Proofs.EdgeAxes
import Lax610153Proofs.PartitionFlux
import Lax610153Proofs.GridFrontier

/-!
# Boundary networks for the leaves of a cell partition
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.Spines Lax610153.GridNetwork
open scoped Classical

private theorem edge_uses_axes {B : Finset Site} {X Y : Finset ℤ}
    (horizontal : ∀ p, hor B p → p.2 ∈ Y) (vertical : ∀ p, ver B p → p.1 ∈ X)
    {u v : Site} (h : edge B u v) : usesAxes X Y u v := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact Or.inr ⟨rfl, horizontal _ e⟩
  · exact Or.inr ⟨rfl, horizontal v e⟩
  · exact Or.inl ⟨rfl, vertical _ e⟩
  · exact Or.inl ⟨rfl, vertical v e⟩

private theorem edge_or_cut_axis {P B : Finset Site} {X Y : Finset ℤ}
    (horizontal : ∀ p, hor B p → hor P p ∨ p.2 ∈ Y)
    (vertical : ∀ p, ver B p → ver P p ∨ p.1 ∈ X)
    {u v : Site} (h : edge B u v) : edge P u v ∨ usesAxes X Y u v := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact (horizontal _ e).imp
      (fun old => Or.inl ⟨old, rfl⟩) (fun axis => Or.inr ⟨rfl, axis⟩)
  · exact (horizontal _ e).imp
      (fun old => Or.inr (Or.inl ⟨old, rfl⟩)) (fun axis => Or.inr ⟨rfl, axis⟩)
  · exact (vertical _ e).imp
      (fun old => Or.inr (Or.inr (Or.inl ⟨old, rfl⟩))) (fun axis => Or.inl ⟨rfl, axis⟩)
  · exact (vertical _ e).imp
      (fun old => Or.inr (Or.inr (Or.inr ⟨old, rfl⟩))) (fun axis => Or.inl ⟨rfl, axis⟩)

private theorem axes_grow {X Y X' Y' : Finset ℤ} {u v : Site}
    (xsub : X ⊆ X') (ysub : Y ⊆ Y') (h : usesAxes X Y u v) : usesAxes X' Y' u v :=
  h.imp (fun h => ⟨h.1, xsub h.2⟩) (fun h => ⟨h.1, ysub h.2⟩)

private theorem edge_mosaic_subset {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {A B : Finset Site} (sub : B ⊆ A) {u v : Site} (h : edge B u v) :
    Set.uIcc (node f g u) (node f g v) ⊆ mosaic f g A := by
  have frontierSub : frontier (mosaic f g B) ⊆ mosaic f g A := by
    have closed := region_isClosed (mosaic_region hf hg B)
    have mosaicSub : mosaic f g B ⊆ mosaic f g A := by
      intro z hz
      obtain ⟨p, hp, tile⟩ := Set.mem_iUnion₂.mp hz
      exact Set.mem_iUnion₂.mpr ⟨p, sub hp, tile⟩
    exact frontier_subset_closure.trans (closed.closure_eq.symm ▸ mosaicSub)
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact ((horizontal_frontier hf hg B _).mpr e).trans frontierSub
  · rw [Set.uIcc_comm]
    exact ((horizontal_frontier hf hg B _).mpr e).trans frontierSub
  · exact ((vertical_frontier hf hg B _).mpr e).trans frontierSub
  · rw [Set.uIcc_comm]
    exact ((vertical_frontier hf hg B _).mpr e).trans frontierSub

/-- The two leaf pieces use only the original cell edges, the leaf's
boundary axes, and the three axes allowed by bisection. All new edges
stay in the sparse leaf region. -/
theorem leaf_network {ι : Type} {S : ι → Segment} {T : Finset ι} {f g : ℤ → ℝ}
    {k : ℕ} {W A : Finset Site} (hf : StrictMono f) (hg : StrictMono g)
    (cost : sides (mosaic f g A) ≤ k) (safe : sparse S T (mosaic f g A))
    {L R : Finset Site} (sub : L ∪ R ⊆ W ∩ A)
    (axes : ∃ X Y : Finset ℤ, X.card ≤ 3 ∧ Y.card ≤ 3 ∧
      ∀ B ∈ ({L,R} : Finset (Finset Site)),
        (∀ p, hor B p → hor (W ∩ A) p ∨ p.2 ∈ Y) ∧
        ∀ p, ver B p → ver (W ∩ A) p ∨ p.1 ∈ X) :
    Network f g W S T k (fun p q => edge L p q ∨ edge R p q) := by
  have left : L ⊆ W ∩ A := fun _ hp => sub (Finset.mem_union_left _ hp)
  have right : R ⊆ W ∩ A := fun _ hp => sub (Finset.mem_union_right _ hp)
  refine ⟨fun p q h => h.imp (edge_swap L p q) (edge_swap R p q), ?_, ?_⟩
  · intro p q h
    rcases h with hL | hR
    · exact ⟨L, fun _ hp => (Finset.mem_inter.mp (left hp)).1, hL⟩
    · exact ⟨R, fun _ hp => (Finset.mem_inter.mp (right hp)).1, hR⟩
  · obtain ⟨X, Y, nx, ny, cut⟩ := axes
    obtain ⟨X₀, Y₀, nx₀, ny₀, hor₀, ver₀⟩ := edge_axes hf hg A
    have support (B : Finset Site) (atLeaf : B ∈ ({L,R} : Finset (Finset Site)))
        (inside : B ⊆ A) {p q : Site} (h : edge B p q) (outside : ¬ edge W p q) :
        usesAxes (X₀ ∪ X) (Y₀ ∪ Y) p q ∧ Set.uIcc (node f g p) (node f g q) ⊆ mosaic f g A := by
      refine ⟨?_, edge_mosaic_subset hf hg inside h⟩
      obtain ⟨horCut, verCut⟩ := cut B atLeaf
      rcases edge_or_cut_axis horCut verCut h with original | cutEdge
      · have atA := (edge_clip W A original).resolve_left outside
        exact axes_grow Finset.subset_union_left Finset.subset_union_left
          (edge_uses_axes hor₀ ver₀ atA)
      · exact axes_grow Finset.subset_union_right Finset.subset_union_right cutEdge
    refine ⟨X₀ ∪ X, Y₀ ∪ Y, mosaic f g A, (Finset.card_union_le _ _).trans (by omega),
      (Finset.card_union_le _ _).trans (by omega), safe, ?_⟩
    intro p q h outside
    rcases h with hL | hR
    · exact support L (Finset.mem_insert_self _ _) (fun _ hp => (Finset.mem_inter.mp (left hp)).2) hL outside
    · exact support R (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (fun _ hp => (Finset.mem_inter.mp (right hp)).2) hR outside

/-- A cell contained in the sparse leaf has at most two axes in each
direction, independent of the original leaf complexity. -/
theorem single_network {ι : Type} {S : ι → Segment} {T : Finset ι} {f g : ℤ → ℝ}
    {W A : Finset Site} (hf : StrictMono f) (hg : StrictMono g) (k : ℕ)
    (safe : sparse S T (mosaic f g A)) {p : Site} (mem : p ∈ W ∩ A) :
    Network f g W S T k (edge {p}) := by
  let X : Finset ℤ := {p.1, p.1 + 1}
  let Y : Finset ℤ := {p.2, p.2 + 1}
  have sizeX : X.card ≤ k + 3 := (Finset.card_insert_le _ _).trans (by simp)
  have sizeY : Y.card ≤ k + 3 := (Finset.card_insert_le _ _).trans (by simp)
  have horizontal (q : Site) (h : hor {p} q) : q.2 ∈ Y := by
    simp only [hor, Finset.mem_singleton] at h
    by_cases same : q = p
    · simp [same, Y]
    · have adjacent : (q.1, q.2 - 1) = p := of_not_not (fun no => h (iff_of_false same no))
      have eq : q.2 = p.2 + 1 := by have := congrArg Prod.snd adjacent; dsimp at this; omega
      simp [Y, eq]
  have vertical (q : Site) (h : ver {p} q) : q.1 ∈ X := by
    simp only [ver, Finset.mem_singleton] at h
    by_cases same : q = p
    · simp [same, X]
    · have adjacent : (q.1 - 1, q.2) = p := of_not_not (fun no => h (iff_of_false same no))
      have eq : q.1 = p.1 + 1 := by have := congrArg Prod.fst adjacent; dsimp at this; omega
      simp [X, eq]
  have inW : ({p} : Finset Site) ⊆ W := Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp mem).1
  have inA : ({p} : Finset Site) ⊆ A := Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp mem).2
  exact ⟨edge_swap _, fun _ _ he => ⟨{p}, inW, he⟩, X, Y, mosaic f g A, sizeX, sizeY, safe,
    fun _ _ he _ => ⟨edge_uses_axes horizontal vertical he, edge_mosaic_subset hf hg inA he⟩⟩

end Lax610153Proofs
