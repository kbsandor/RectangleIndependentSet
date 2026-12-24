import Lax610153Proofs.LocalSign
import Lax610153Proofs.ChamberDegree

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridIndex Lax610153.PlaneNet

variable {H G : Net} {p q v : Site} {W C D : Finset Site}

/-- A single component of a cell boundary can be filled by parity.
At every vertex either all incident edges are selected or none are. -/
theorem fill_component (C : Finset Site) (p : Site) :
    ∃ T : Finset Site, ∀ x y, edge T x y ↔ Relation.ReflTransGen (edge C) p x ∧ edge C x y := by
  let R := Relation.ReflTransGen (edge C) p
  let F : Net := fun x y => R x ∧ edge C x y
  have net : Drawing F := by
    refine ⟨fun {x y} h => ⟨h.1.tail h.2,grid_edge_symm h.2⟩,
      fun h => grid_edge_unit h.2, (grid_net C).fin.subset ?_⟩
    rintro x ⟨y,h⟩
    exact ⟨y,h.2⟩
  have even (x : Site) : evenAt F x := by
    by_cases hit : R x
    · simpa [evenAt,F,hit] using rim_even C x
    · simp [evenAt,F,hit]
  obtain ⟨T,eq⟩ := fill_even net even
  refine ⟨T,fun x y => ?_⟩
  rw [eq]

/-- The exterior sign is shared across every wall edge. Interior
signs agree by chamber connectivity. Thus a selected boundary
component cannot omit a second boundary component. -/
theorem chamber_boundary_connected (net : Drawing H) (conn : connected H) (ro : robust H)
    (third : ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q)
    (face : chamber H C) : connected (edge C) := by
  intro p hp q hq
  let R := Relation.ReflTransGen (edge C) p
  obtain ⟨T,eq⟩ := fill_component C p
  choose a sign using local_sign eq
  have shared (x y : Site) (e : H x y) : a x ↔ a y := by
    obtain ⟨z,zx,zy,off⟩ := unoccupied_side net ro third face e
    have sx := sign x z zx
    have sy := sign y z zy
    simp only [off,and_false,false_iff] at sx sy
    exact not_iff_not.mp (sx.symm.trans sy)
  have sub := chamber_boundary face net
  have lift {v : Site} (hv : v ∈ support (edge C)) : v ∈ support H :=
    hv.imp fun y e => sub _ _ e
  have path := conn p (lift hp) q (lift hq)
  have same : a p ↔ a q := by
    clear hq
    induction path with
    | refl => rfl
    | tail _ e ih => exact ih.trans (shared _ _ e)
  obtain ⟨x,xc,xp⟩ := rim_occupied hp
  obtain ⟨y,yc,yq⟩ := rim_occupied hq
  have inside := shade_constant face (W := T)
    (fun i j h => sub _ _ ((eq _ _).mp h).2) xc yc
  have start := sign p x xp
  have finish := sign q y yq
  have here : R p := .refl
  change R q
  change x ∈ T ↔ (R p ∧ x ∈ C ↔ a p) at start
  change y ∈ T ↔ (R q ∧ y ∈ C ↔ a q) at finish
  simp [xc,here,same] at start
  simp [yc] at finish
  by_contra no
  simp [no] at finish
  exact not_iff_self (finish.symm.trans (inside.symm.trans start))

theorem chamber_cycle (net : Drawing H) (conn : connected H) (ro : robust H)
    (third : ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q)
    (face : chamber H C) : cycle (edge C) := by
  refine ⟨grid_net C,?_,chamber_boundary_connected net conn ro third face,
    chamber_degree net ro face⟩
  obtain ⟨x,hx,low⟩ := Finset.exists_min_image C (fun x => x.1) face.1
  have no : west x ∉ C := by
    intro mem
    have le := low _ mem
    simp [west] at le
  exact ⟨x,north x,(rim_north _ _).mpr fun e => no (e.mp hx)⟩

end Lax610153Proofs
