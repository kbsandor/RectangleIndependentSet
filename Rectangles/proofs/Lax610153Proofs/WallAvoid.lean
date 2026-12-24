import Lax610153Proofs.WallShade
import Lax610153Proofs.CornerGates
import Lax610153Proofs.GridFrontier

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.PlaneNet
open scoped Classical

/-- A wall of the drawing misses the interior of a chamber, including
at both of the wall's endpoints. -/
theorem wall_avoid {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {H : Net} {C : Finset Site} (net : Drawing H) (ro : robust H)
    (third : ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q) (face : chamber H C) :
    Disjoint (lines f g H) (interior (mosaic f g C)) := by
  have horizontal (p : Site) (hit : H p (east p)) (z : Point)
      (on : z ∈ Set.uIcc (node f g p) (node f g (east p)))
      (inside : z ∈ interior (mosaic f g C)) : False := by
    rw [horizontal_edge_eq hf] at on
    have y : z.2 = g p.2 := Set.mem_singleton_iff.mp on.2
    have upper : z ∈ boxSet (square f g p) := by
      refine ⟨on.1,?_⟩
      change g p.2 ≤ z.2 ∧ z.2 ≤ g (p.2+1)
      exact ⟨y.ge,y.le.trans (hg.monotone (by omega))⟩
    have lower : z ∈ boxSet (square f g (south p)) := by
      refine ⟨on.1,?_⟩
      change g (p.2-1) ≤ z.2 ∧ z.2 ≤ g (p.2-1+1)
      rw [y,sub_add_cancel]
      exact ⟨hg.monotone (by omega),le_rfl⟩
    exact (separate_wall net ro third face p).1 hit
      (incident_occupied hf hg inside upper) (incident_occupied hf hg inside lower)
  have vertical (p : Site) (hit : H p (north p)) (z : Point)
      (on : z ∈ Set.uIcc (node f g p) (node f g (north p)))
      (inside : z ∈ interior (mosaic f g C)) : False := by
    rw [vertical_edge_eq hg] at on
    have x : z.1 = f p.1 := Set.mem_singleton_iff.mp on.1
    have right : z ∈ boxSet (square f g p) := by
      refine ⟨?_,on.2⟩
      change f p.1 ≤ z.1 ∧ z.1 ≤ f (p.1+1)
      exact ⟨x.ge,x.le.trans (hf.monotone (by omega))⟩
    have left : z ∈ boxSet (square f g (west p)) := by
      refine ⟨?_,on.2⟩
      change f (p.1-1) ≤ z.1 ∧ z.1 ≤ f (p.1-1+1)
      rw [x,sub_add_cancel]
      exact ⟨hf.monotone (by omega),le_rfl⟩
    exact (separate_wall net ro third face p).2 hit
      (incident_occupied hf hg inside right) (incident_occupied hf hg inside left)
  apply Set.disjoint_left.mpr
  rintro z ⟨p,q,hit,on⟩ inside
  rcases net.unit hit with eastward | northward | westward | southward
  · subst q
    exact horizontal p hit z on inside
  · subst q
    exact vertical p hit z on inside
  · subst p
    rw [Set.uIcc_comm] at on
    exact horizontal q (net.sym hit) z on inside
  · subst p
    rw [Set.uIcc_comm] at on
    exact vertical q (net.sym hit) z on inside

/-- The boundary of a nonempty finite cell set supplies at least three
vertices to any drawing containing its edges. -/
theorem third_vertex {W : Finset Site} {H : Net} (ne : W.Nonempty)
    (sub : ∀ x y, edge W x y → H x y) :
    ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q := by
  obtain ⟨x,hx,lowest⟩ := Finset.exists_min_image W Prod.snd ne
  have absent : south x ∉ W := by
    intro hit
    have le := lowest (south x) hit
    change x.2 ≤ x.2-1 at le
    omega
  have first : edge W x (east x) :=
    (rim_east W x).mpr (fun eq => absent (eq.mp hx))
  obtain ⟨u,v,uv,xu,xv⟩ := grid_two W x ⟨east x,first⟩
  have xNeU := grid_no_self (grid_edge_unit xu)
  have xNeV := grid_no_self (grid_edge_unit xv)
  have xIn : x ∈ support H := ⟨u,sub _ _ xu⟩
  have uIn : u ∈ support H := ⟨x,sub _ _ (grid_edge_symm xu)⟩
  have vIn : v ∈ support H := ⟨x,sub _ _ (grid_edge_symm xv)⟩
  intro p q
  by_contra none
  have atEnds (z : Site) (hz : z ∈ support H) : z = p ∨ z = q := by
    by_contra! different
    exact none ⟨z,hz,different⟩
  rcases atEnds x xIn with xp | xq <;> rcases atEnds u uIn with up | uq <;>
    rcases atEnds v vIn with vp | vq <;> grind

end Lax610153Proofs
