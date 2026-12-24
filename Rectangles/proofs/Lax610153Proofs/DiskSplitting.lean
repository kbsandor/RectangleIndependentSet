import Lax610153Proofs.InheritedInterval
import Lax610153Proofs.ArcGrid
import Lax610153Proofs.PartitionImage
import Lax610153Proofs.NetPaths
import Lax610153Proofs.WallAvoid
import Lax610153Proofs.ChamberCycle
import Lax610153Proofs.ChamberPartition
import Lax610153Proofs.PuncturedArc
import Lax610153Proofs.ChainCycle
import Lax610153Proofs.RimComplete
import Lax610153.DiskFaces

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridIndex Lax610153.PlaneNet

variable {H G : Net} {p q v : Site} {W C D : Finset Site}
variable {f g : ℤ → ℝ} {K A B : Region} {m : ℕ}
open Lax610153.DiskFaces Lax610153.Detours

/-- The old boundary together with the new simple arc stays connected
when any one vertex is removed. This includes a contact in the middle
of the arc, a common subinterval, and a boundary-only arc. -/
theorem robust_cut (hf : StrictMono f) (hg : StrictMono g) {P : Region} {a b : Point}
    (disk : IsDisk P) (left : a ∈ frontier P) (right : b ∈ frontier P)
    (cut : arc a b m K) (inside : K ⊆ P)
    (net : Drawing H) (image : lines f g H = frontier P ∪ K) :
    connected H ∧ robust H := by
  have after (z : Point) : IsPreconnected (lines f g H \ {z}) := by
    rw [image]
    exact punctured_arc cut left right (punctured_disk disk z)
  obtain ⟨B,_,enclose⟩ := region_enclosing_box disk.1
  let z : Point := (B.x.hi+1,B.y.hi)
  have out : z ∉ P := by
    intro hz
    have loc : z ∈ boxSet B := interior_subset (enclose hz)
    have bad : B.x.hi+1 ≤ B.x.hi := loc.1.2
    linarith
  have all : lines f g H ⊆ P := by
    rw [image]
    exact Set.union_subset (region_isClosed disk.1).frontier_subset inside
  have removeOutside : lines f g H \ {z} = lines f g H :=
    Set.Subset.antisymm Set.sdiff_subset fun _ h =>
      ⟨h,fun eq => out ((Set.mem_singleton_iff.mp eq) ▸ all h)⟩
  have conn := lines_connected hf hg net (by simpa only [removeOutside] using after z)
  exact ⟨conn,lines_robust hf hg net (fun _ _ => after _) conn⟩

theorem parent_cycle (hf : StrictMono f) (hg : StrictMono g) (ne : W.Nonempty)
    (disk : IsDisk (mosaic f g W)) : cycle (edge W) := by
  obtain ⟨z,hz,_⟩ := third_vertex (H := edge W) ne (fun _ _ h => h) (0,0) (0,0)
  refine ⟨grid_net W,⟨z,hz⟩,lines_connected hf hg (grid_net W) ?_,disk_two hf hg W disk⟩
  obtain ⟨_,γ,cont,_,_,image⟩ := disk
  rw [boundary_lines hf hg,← image]
  exact isPreconnected_Icc.image γ cont

/-- Components of the cell adjacency graph with the drawn edges
blocked give the required faces. The cells can meet at grid vertices,
so connectedness concerns open faces. -/
theorem grid_faces (hf : StrictMono f) (hg : StrictMono g) (ne : W.Nonempty)
    (disk : IsDisk (mosaic f g W))
    (a : node f g p ∈ frontier (mosaic f g W)) (b : node f g q ∈ frontier (mosaic f g W))
    (diff : p ≠ q) (draw : Drawing H) (cut : arc (node f g p) (node f g q) m (lines f g H))
    (inside : lines f g H ⊆ mosaic f g W)
    (parity : ∀ v, evenAt H v ↔ v ≠ p ∧ v ≠ q) :
    ∃ J, Faces (mosaic f g W) (lines f g H) (node f g p) (node f g q) J := by
  let G := overlayNet (edge W) H
  have old : ∀ x y, edge W x y → G x y := fun _ _ e => Or.inl e
  have third := third_vertex ne old
  have net : Drawing G := overlay_drawing (grid_net W) draw
  have image : lines f g G = frontier (mosaic f g W) ∪ lines f g H := by
    unfold G
    rw [overlay_lines,boundary_lines hf hg]
  obtain ⟨conn,ro⟩ := robust_cut hf hg disk a b cut inside net image
  obtain ⟨J,existsJ,part,eq,dis⟩ := chamber_cover net ne old
  obtain ⟨j,sub,cover,apart,each⟩ := partition_image hf hg existsJ part eq dis
  refine ⟨_,j,sub,cover,apart,?_,each,?_,?_,?_⟩
  · intro L hl
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hl
    refine ⟨mosaic_region hf hg C,?_⟩
    rw [← boundary_lines hf hg]
    exact cycle_curve hf hg (chamber_cycle net conn ro third (part C hc).2)
  · intro L hl
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hl
    rw [← boundary_lines hf hg C, ← image]
    exact lines_mono _ _ (chamber_boundary (part C hc).2 net)
  · intro L hl
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hl
    exact (wall_avoid hf hg net ro third (part C hc).2).mono_left
      (lines_mono _ _ (fun _ _ h => Or.inr h))
  · intro A B cl cr coverAB meet connectedA connectedB L hl
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hl
    exact inherited_interval hf hg disk (parent_cycle hf hg ne disk) diff draw inside parity
      (part C hc).1 (part C hc).2 cl cr coverAB meet connectedA connectedB

/-- Lines 1238–1244 with arbitrary intermediate contacts. -/
theorem disk_splitting : DiskSplitting := by
  intro P K a b m disk left right diff cut inside
  obtain ⟨f,g,W,p,q,H,hf,hg,ne,rfl,rfl,rfl,draw,rfl,parity⟩ := arc_grid disk diff cut
  exact grid_faces hf hg ne disk left right (fun eq => diff (congrArg (node f g) eq))
    draw cut inside parity

end Lax610153Proofs
