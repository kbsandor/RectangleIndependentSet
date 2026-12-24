import Lax610153.PlaneNet
import Lax610153Proofs.CornerGates

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridIndex Lax610153.PlaneNet

variable {H G : Net} {p q v : Site} {W C D : Finset Site}

theorem grid_edge_symm (e : edge W p q) : edge W q p := by unfold edge at *; tauto

theorem grid_edge_unit (e : edge W p q) : neighbor p q := by
  rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem grid_neighbor_iff : neighbor p q ↔
    q = east p ∨ q = west p ∨ q = north p ∨ q = south p := by
  simp only [neighbor,east,west,north,south,Prod.ext_iff]
  omega

theorem grid_no_self (e : neighbor p q) : p ≠ q := by
  intro eq
  subst q
  simp only [neighbor,east,north,Prod.ext_iff] at e
  omega

theorem grid_net (W : Finset Site) : Drawing (edge W) := by
  refine ⟨fun e => grid_edge_symm e,fun e => grid_edge_unit e,?_⟩
  let A := W ∪ (W.image east) ∪ (W.image north)
  let B := A ∪ A.image east ∪ A.image north
  have ho (x : Site) (hx : hor W x) : x ∈ A := by
    by_cases hit : x ∈ W
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hit)
    have mem : south x ∈ W := by
      by_contra no
      exact hx (iff_of_false hit no)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨south x,mem,by simp [south,north]⟩)
  have ve (x : Site) (hx : ver W x) : x ∈ A := by
    by_cases hit : x ∈ W
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hit)
    have mem : west x ∈ W := by
      by_contra no
      exact hx (iff_of_false hit no)
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨west x,mem,by simp [west,east]⟩))
  refine B.finite_toSet.subset ?_
  rintro x ⟨y,⟨hh,rfl⟩ | ⟨hh,rfl⟩ | ⟨vv,rfl⟩ | ⟨vv,rfl⟩⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (ho x hh))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (ho y hh)))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (ve x vv))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (ve y vv))

@[simp] theorem rim_east (W : Finset Site) (p : Site) :
    edge W p (east p) ↔ ¬(p ∈ W ↔ south p ∈ W) := by
  obtain ⟨x,y⟩ := p
  simp [edge,hor,ver,east,north,south]
  try omega

@[simp] theorem rim_north (W : Finset Site) (p : Site) :
    edge W p (north p) ↔ ¬(p ∈ W ↔ west p ∈ W) := by
  obtain ⟨x,y⟩ := p
  simp [edge,hor,ver,east,north,west]
  try omega

@[simp] theorem rim_west (W : Finset Site) (p : Site) :
    edge W p (west p) ↔ ¬(west p ∈ W ↔ south (west p) ∈ W) := by
  rw [show edge W p (west p) ↔ edge W (west p) p from ⟨grid_edge_symm,grid_edge_symm⟩]
  simpa only [show east (west p) = p by simp [east,west]] using rim_east W (west p)

@[simp] theorem rim_south (W : Finset Site) (p : Site) :
    edge W p (south p) ↔ ¬(south p ∈ W ↔ south (west p) ∈ W) := by
  rw [show edge W p (south p) ↔ edge W (south p) p from ⟨grid_edge_symm,grid_edge_symm⟩]
  simpa only [show north (south p) = p by simp [north,south], show west (south p) = south (west p) by rfl] using rim_north W (south p)

theorem rim_even (W : Finset Site) (p : Site) : evenAt (edge W) p := by
  simp only [evenAt,rim_east,rim_north,rim_west,rim_south]
  tauto

theorem chamber_boundary (face : chamber H C) (net : Drawing H) :
    ∀ p q, edge C p q → H p q := by
  have horEdge (x : Site) (e : hor C x) : H x (east x) := by
    have xy : north (south x) = x := by simp [north,south]
    by_contra no
    have step : ¬cross H (south x) x := by
      obtain ⟨u,v⟩ := x
      simp [cross,north,east,south] at no ⊢
      grind
    have back : ¬cross H x (south x) := by unfold cross at *; tauto
    exact e ⟨fun hx => face.2.2 x hx _ ⟨Or.inr (Or.inr (Or.inr xy)),back⟩,
      fun hy => face.2.2 _ hy _ ⟨Or.inr (Or.inl xy),step⟩⟩
  have verEdge (x : Site) (e : ver C x) : H x (north x) := by
    have xy : east (west x) = x := by simp [east,west]
    by_contra no
    have step : ¬cross H (west x) x := by
      obtain ⟨u,v⟩ := x
      simp [cross,north,east,west] at no ⊢
      grind
    have back : ¬cross H x (west x) := by unfold cross at *; tauto
    exact e ⟨fun hx => face.2.2 x hx _ ⟨Or.inr (Or.inr (Or.inl xy)),back⟩,
      fun hy => face.2.2 _ hy _ ⟨Or.inl xy,step⟩⟩
  intro x y e
  rcases e with ⟨hh,rfl⟩ | ⟨hh,rfl⟩ | ⟨vv,rfl⟩ | ⟨vv,rfl⟩
  · exact horEdge _ hh
  · exact net.sym (horEdge _ hh)
  · exact verEdge _ vv
  · exact net.sym (verEdge _ vv)

theorem shade_constant (face : chamber H C)
    (sub : ∀ x y, edge W x y → H x y)
    (hp : p ∈ C) (hq : q ∈ C) : p ∈ W ↔ q ∈ W := by
  have path := face.2.1 p hp q hq
  clear hp hq
  induction path with
  | refl => rfl
  | @tail x y _ step ih =>
    apply ih.trans
    obtain ⟨move,no⟩ := step
    by_contra diff
    apply no
    rcases move with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl,sub _ _ ((rim_north _ _).mpr (by simpa [west,east,iff_comm] using diff))⟩
    · exact Or.inr (Or.inl ⟨rfl,sub _ _ ((rim_east _ _).mpr (by simpa [south,north,iff_comm] using diff))⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,sub _ _ ((rim_north _ _).mpr (by simpa [west,east] using diff))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,sub _ _ ((rim_east _ _).mpr (by simpa [south,north] using diff))⟩))

end Lax610153Proofs
