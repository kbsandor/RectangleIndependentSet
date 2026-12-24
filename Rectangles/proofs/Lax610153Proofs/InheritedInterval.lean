import Lax610153Proofs.BoundarySide
import Lax610153Proofs.OuterEdges
import Lax610153Proofs.OuterFill
import Lax610153Proofs.NetParity
import Lax610153Proofs.FillEven

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridIndex Lax610153.PlaneNet

variable {H G : Net} {p q v : Site} {W C D : Finset Site}
variable {f g : ℤ → ℝ} {K A B : Region} {m : ℕ}

def overlayNet (H G : Net) : Net := fun x y => H x y ∨ G x y

theorem overlay_drawing (a : Drawing H) (b : Drawing G) : Drawing (overlayNet H G) := by
  refine ⟨fun e => e.imp a.sym b.sym,fun e => e.elim a.unit b.unit,
    (a.fin.union b.fin).subset ?_⟩
  rintro x ⟨y,h⟩
  exact h.imp (fun e => ⟨y,e⟩) (fun e => ⟨y,e⟩)

theorem overlay_lines (f g : ℤ → ℝ) (H G : Net) :
    lines f g (overlayNet H G) = lines f g H ∪ lines f g G := by
  ext z
  constructor
  · rintro ⟨x,y,e,h⟩
    exact e.imp (fun a => ⟨x,y,a,h⟩) (fun a => ⟨x,y,a,h⟩)
  · rintro (⟨x,y,e,h⟩ | ⟨x,y,e,h⟩)
    · exact ⟨x,y,Or.inl e,h⟩
    · exact ⟨x,y,Or.inr e,h⟩

theorem lines_mono (f g : ℤ → ℝ) (sub : ∀ x y, H x y → G x y) :
    lines f g H ⊆ lines f g G := by
  rintro z ⟨x,y,e,h⟩
  exact ⟨x,y,sub x y e,h⟩

/-- Fill the symmetric difference of the cutting arc and one boundary
interval. Repeated boundary contacts and overlaps are allowed. Every
cell of one chamber has the same membership in this filling. -/
theorem inherited_interval (hf : StrictMono f) (hg : StrictMono g)
    (disk : IsDisk (mosaic f g W)) (cy : cycle (edge W))
    (ne : p ≠ q) (draw : Drawing H) (inside : lines f g H ⊆ mosaic f g W)
    (parity : ∀ v, evenAt H v ↔ v ≠ p ∧ v ≠ q)
    (cw : C ⊆ W) (face : chamber (overlayNet (edge W) H) C)
    (cl : IsClosed A) (cr : IsClosed B) (union : A ∪ B = frontier (mosaic f g W))
    (joint : A ∩ B = {node f g p,node f g q}) (ac : IsPreconnected A) (bc : IsPreconnected B) :
    frontier (mosaic f g C) ⊆ A ∪ lines f g H ∨ frontier (mosaic f g C) ⊆ B ∪ lines f g H := by
  obtain ⟨L,part,old,inA,inB,odd⟩ := boundary_side hf hg disk ne cl cr union joint ac bc
  have even (x : Site) : evenAt (toggleNet L H) x :=
    (toggle_even _ _ _).mpr ((odd x).trans (parity x).symm)
  obtain ⟨T,fill⟩ := fill_even (toggle_draw part draw) even
  have sub (x y : Site) (e : edge T x y) : overlayNet (edge W) H x y := by
    rw [fill] at e
    by_cases cut : H x y
    · exact Or.inr cut
    exact Or.inl (old _ _ (by unfold toggleNet at e; tauto))
  have within : lines f g (edge T) ⊆ mosaic f g W := by
    apply (lines_mono f g sub).trans
    rw [overlay_lines, boundary_lines hf hg]
    exact Set.union_subset (region_isClosed disk.1).frontier_subset inside
  have tw := outer_fill cy (outer_edges hf hg within)
  obtain ⟨u,uc⟩ := face.1
  have const (x : Site) (hx : x ∈ C) : x ∈ T ↔ u ∈ T := shade_constant face sub hx uc
  have classify {x y : Site} (e : edge C x y) (notCut : ¬H x y) :
      edge W x y ∧ (L x y ↔ u ∈ T) := by
    have op := chamber_boundary face (overlay_drawing (grid_net W) draw) x y e
    have original := op.resolve_right notCut
    have both := rim_shared tw cw const e original
    rw [fill] at both
    exact ⟨original,by simpa [toggleNet,notCut] using both⟩
  rw [← boundary_lines hf hg C]
  by_cases side : u ∈ T
  · left
    rintro z ⟨x,y,e,hit⟩
    by_cases cut : H x y
    · exact Or.inr ⟨x,y,cut,hit⟩
    exact Or.inl (inA x y ((classify e cut).2.mpr side) hit)
  · right
    rintro z ⟨x,y,e,hit⟩
    by_cases cut : H x y
    · exact Or.inr ⟨x,y,cut,hit⟩
    obtain ⟨original,which⟩ := classify e cut
    exact Or.inl (inB x y original (fun a => side (which.mp a)) hit)

end Lax610153Proofs
