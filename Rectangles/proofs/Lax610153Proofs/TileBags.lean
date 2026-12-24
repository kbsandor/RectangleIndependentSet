import Lax610153Proofs.CotreeCut
import Lax610153Proofs.CellParents
import Lax610153Proofs.TreeLabels
import Lax610153Proofs.TileLabelling

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.TriangleGrid Lax610153.GridCotree
variable {a b : ℤ}

open Lax610153.LinkGraph Lax610153.PlanarBags

theorem bag_size {α : Type} (tag : Site → α) (labels : α → Finset α) {d : ℕ}
    (size : ∀ x, (labels x).card ≤ d+1) (a b : ℤ) (t : Triangle) :
    (bag a b tag labels t).card ≤ 3*(d+1) := by
  have small : (vertices t).card ≤ 3 := by
    unfold vertices
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
  calc
    _ ≤ ∑ p ∈ vertices t, (labels (tag (anchor a b p))).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ vertices t, (d+1) := Finset.sum_le_sum fun _ _ => size _
    _ ≤ _ := by simpa only [Finset.sum_const,smul_eq_mul] using Nat.mul_le_mul_right (d+1) small

/-- The triangulation lives on cells. Contracting the linked cells of
each tile respects the supplied parent edges, so depth is measured in
tiles even when a predecessor walk visits many cells in the same tile. -/
theorem grid_bags {α : Type} [Finite α] (G : SimpleGraph α)
    (ha : 0 < a) (hb : 0 < b) (tag : Site → α)
    (blocks : ∀ x, ((board a b).filter (fun p => tag p = x)).Nonempty ∧
      linked ((board a b).filter (fun p => tag p = x)))
    (adj : ∀ x y, G.Adj x y → ∃ p ∈ board a b, ∃ q ∈ board a b,
      tag p = x ∧ tag q = y ∧ neighbor p q)
    (D : SimpleGraph α) (root : α) (d : ℕ) (sub : D ≤ G) (tree : D.IsTree)
    (depth : ∀ x, ∃ p : D.Walk root x, p.IsPath ∧ p.length ≤ d) :
    ∃ (N : Type) (T : SimpleGraph N) (B : N → Finset α),
      Finite N ∧ RimTreeDecomposition G T B ∧
      (∀ x, ∃ t, x ∈ B t) ∧ ∀ t, (B t).card ≤ 3*(d+1) := by
  obtain ⟨parent,level,labels,older,self,only⟩ := tree_labels D root d tree depth
  obtain ⟨r,prev,ht,mem,rt,step⟩ := cell_parents (board a b) tag root parent level
    (fun x ne => (older x ne).2.1) blocks (fun x ne => adj _ _ (sub (older x ne).1.symm))
  let R : CellTree a b := ⟨r,prev,ht,mem,fun p hp ne => by
    obtain ⟨x,y,z,_⟩ := step p hp ne
    exact ⟨x,y,z⟩⟩
  let T := linkGraph (faces a b) (retained R) firstFace secondFace
  let B := fun t : ↥(faces a b) => bag a b tag labels t.val
  have contains {p : Site} (hp : p ∈ board a b) {t : Triangle} (pt : p ∈ vertices t) :
      tag p ∈ bag a b tag labels t := by
    apply Finset.mem_biUnion.mpr
    exact ⟨_,pt,by simpa [anchor,hp] using (self (tag p)).1⟩
  refine ⟨_,T,B,inferInstance,⟨cotree_is_tree ha hb R,?_,?_⟩,?_,fun t =>
    bag_size tag labels (fun x => (self x).2) a b t.val⟩
  · intro z
    let S := fun p => z ∈ labels (tag p)
    have up (p : Site) (hp : p ∈ board a b) (sp : S p) (diff : tag p ≠ z) :
        p ≠ R.root ∧ S (R.prev p) := by
      obtain ⟨ne,above⟩ := only (tag p) z sp (Ne.symm diff)
      have neq : p ≠ r := by rintro rfl; exact ne rt
      refine ⟨neq,?_⟩
      change z ∈ labels (tag (prev p))
      rcases (step p hp neq).2.2.2 with same | ⟨_,eq⟩
      · rw [same]; exact sp
      · rw [eq]; exact above
    have down (p : Site) (hp : p ∈ board a b) (ne : p ≠ R.root) (sp : S (R.prev p)) :
        S p := by
      change z ∈ labels (tag (prev p)) at sp
      rcases (step p hp ne).2.2.2 with same | ⟨nz,eq⟩
      · rw [same] at sp; exact sp
      · rw [eq] at sp; exact (older _ nz).2.2 sp
    have full (p : Site) (_ : p ∈ board a b) (same : tag p = z) : S p := by
      unfold S; rw [same]; exact (self z).1
    have occ : {t | z ∈ B t} = {t : ↥(faces a b) | sees a b S t.val} := by
      ext t
      simp [sees,S,B,bag]
    rw [occ]
    exact link_connected _ _ _ _ (retained_valid R) _ (cotree_cut ha hb R tag z S
      (blocks z).2 full up down)
  · intro x y xy
    obtain ⟨p,hp,q,hq,rfl,rfl,hn⟩ := adj x y xy
    obtain ⟨t,ht,pt,qt⟩ := neighbors_share_face hp hq hn
    exact ⟨⟨t,ht⟩,contains hp pt,contains hq qt⟩
  · intro x
    obtain ⟨p,mem⟩ := (blocks x).1
    obtain ⟨hp,rfl⟩ := Finset.mem_filter.mp mem
    exact ⟨⟨_,(cell_face hp).1⟩,contains hp (cell_face hp).2⟩

/-- Revised TeX 875–889. The exterior seam and the extra triangles
are auxiliary. No extra vertices occur in the bags. Point contact
alone is never used for an edge of the tile graph. -/
theorem tile_bags : TileBags := by
  intro B V size cover apart reg D root d sub tree depth
  obtain ⟨a,b,tag,ha,hb,blocks,adj⟩ := tile_labelling V root size cover apart reg
  refine grid_bags (tileGraph V) ha hb tag ?_ adj D root d sub tree depth
  intro x
  convert blocks x using 2 <;> ext <;> simp

end Lax610153Proofs
