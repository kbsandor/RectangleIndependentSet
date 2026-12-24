import Lax610153.BoundaryTime
import Lax610153Proofs.SplitNetwork

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.BoundaryTime
open scoped Classical

private def west (x : Site) : Site := (x.1-1,x.2)
private def south (x : Site) : Site := (x.1,x.2-1)

private theorem edge_east {W : Finset Site} {x : Site} (h : hor W x) : edge W x (east x) :=
  Or.inl ⟨h,rfl⟩

private theorem edge_north {W : Finset Site} {x : Site} (h : ver W x) : edge W x (north x) :=
  Or.inr (Or.inr (Or.inl ⟨h,rfl⟩))

private theorem edge_west {W : Finset Site} {x : Site} (h : hor W (west x)) : edge W x (west x) :=
  Or.inr (Or.inl ⟨h,by simp [east,west]⟩)

private theorem edge_south {W : Finset Site} {x : Site} (h : ver W (south x)) : edge W x (south x) :=
  Or.inr (Or.inr (Or.inr ⟨h,by simp [north,south]⟩))

private theorem occupied_direction {W : Finset Site} {x : Site} (ex : ∃ y, edge W x y) :
    hor W x ∨ hor W (west x) ∨ ver W x ∨ ver W (south x) := by
  obtain ⟨y,e⟩ := ex
  rcases e with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (by simpa [east,west] using h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (by simpa [north,south] using h)))

/-- The occupied quadrants around a grid vertex change an even number
of times, so a boundary vertex has at least two boundary neighbors. -/
theorem grid_two (W : Finset Site) (x : Site) (ex : ∃ y, edge W x y) :
    ∃ u v, u ≠ v ∧ edge W x u ∧ edge W x v := by
  by_contra none
  have avoid (u v : Site) (ne : u ≠ v) (hu : edge W x u) : ¬ edge W x v :=
    fun hv => none ⟨u,v,ne,hu,hv⟩
  have ew : east x ≠ west x := by simp [east,west,Prod.ext_iff]; omega
  have en : east x ≠ north x := by simp [east,north,Prod.ext_iff]
  have es : east x ≠ south x := by simp [east,south,Prod.ext_iff]
  have wn : west x ≠ north x := by simp [west,north,Prod.ext_iff]
  have ws : west x ≠ south x := by simp [west,south,Prod.ext_iff]
  have ns : north x ≠ south x := by simp [north,south,Prod.ext_iff]; omega
  let a := x ∈ W
  let b := west x ∈ W
  let c := (x.1-1,x.2-1) ∈ W
  let d := south x ∈ W
  have eastTest : hor W x ↔ ¬ (a ↔ d) := Iff.rfl
  have westTest : hor W (west x) ↔ ¬ (b ↔ c) := Iff.rfl
  have northTest : ver W x ↔ ¬ (a ↔ b) := Iff.rfl
  have southTest : ver W (south x) ↔ ¬ (d ↔ c) := Iff.rfl
  rcases occupied_direction ex with h | h | h | h
  · have w : ¬ hor W (west x) := fun hit => avoid _ _ ew (edge_east h) (edge_west hit)
    have n : ¬ ver W x := fun hit => avoid _ _ en (edge_east h) (edge_north hit)
    have s : ¬ ver W (south x) := fun hit => avoid _ _ es (edge_east h) (edge_south hit)
    rw [eastTest] at h
    rw [westTest,not_not] at w
    rw [northTest,not_not] at n
    rw [southTest,not_not] at s
    exact h (n.trans (w.trans s.symm))
  · have e : ¬ hor W x := fun hit => avoid _ _ ew.symm (edge_west h) (edge_east hit)
    have n : ¬ ver W x := fun hit => avoid _ _ wn (edge_west h) (edge_north hit)
    have s : ¬ ver W (south x) := fun hit => avoid _ _ ws (edge_west h) (edge_south hit)
    rw [westTest] at h
    rw [eastTest,not_not] at e
    rw [northTest,not_not] at n
    rw [southTest,not_not] at s
    exact h (n.symm.trans (e.trans s))
  · have e : ¬ hor W x := fun hit => avoid _ _ en.symm (edge_north h) (edge_east hit)
    have w : ¬ hor W (west x) := fun hit => avoid _ _ wn.symm (edge_north h) (edge_west hit)
    have s : ¬ ver W (south x) := fun hit => avoid _ _ ns (edge_north h) (edge_south hit)
    rw [northTest] at h
    rw [eastTest,not_not] at e
    rw [westTest,not_not] at w
    rw [southTest,not_not] at s
    exact h (e.trans (s.trans w.symm))
  · have e : ¬ hor W x := fun hit => avoid _ _ es.symm (edge_south h) (edge_east hit)
    have w : ¬ hor W (west x) := fun hit => avoid _ _ ws.symm (edge_south h) (edge_west hit)
    have n : ¬ ver W x := fun hit => avoid _ _ ns.symm (edge_south h) (edge_north hit)
    rw [southTest] at h
    rw [eastTest,not_not] at e
    rw [westTest,not_not] at w
    rw [northTest,not_not] at n
    exact h (e.symm.trans (n.trans w))

private theorem corner_has_edge {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {z : Point × Bool} (hz : z ∈ corners (mosaic f g W)) :
    ∃ x : Site, node f g x = z.1 ∧ ∃ y, edge W x y := by
  obtain ⟨x,eq⟩ := grid_corners hf hg W hz
  refine ⟨x,eq,?_⟩
  by_contra no
  have same (r : Bool) : quadrant (mosaic f g W) (node f g x) r true ↔
      quadrant (mosaic f g W) (node f g x) r false := by
    rw [cell_quadrant hf hg,cell_quadrant hf hg]
    by_contra diff
    cases r
    · exact no ⟨west x,edge_west diff⟩
    · exact no ⟨east x,edge_east diff⟩
  simp only [corners,Set.mem_ofPred_eq,← eq] at hz
  rw [propext (same false),propext (same true)] at hz
  tauto

/-- Every corner incidence is based at a point on the frontier. -/
theorem corner_is_boundary {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Point × Bool) (hp : p ∈ corners (mosaic f g W)) :
    p.1 ∈ frontier (mosaic f g W) := by
  obtain ⟨x,eq,y,hy⟩ := corner_has_edge hf hg W hp
  rw [← eq]
  exact edge_frontier hf hg hy Set.left_mem_uIcc

/-- A clock injective on the frontier identifies the distinct corner
positions. Each such time can count at most two corner incidences. -/
theorem corner_times {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (t : Point → ℝ) (inj : Set.InjOn t (frontier (mosaic f g W))) :
    ∃ D : Finset ℝ, (∀ u, u ∈ D ↔ ∃ z ∈ corners (mosaic f g W), t z.1 = u) ∧
      sides (mosaic f g W) ≤ 2*D.card ∧ ∀ u ∈ D, times W (t ∘ node f g) u := by
  let C := corners (mosaic f g W)
  have fin := corners_finite (mosaic_region hf hg W)
  let D := fin.toFinset.image (fun z => t z.1)
  have timesMem (u : ℝ) : u ∈ D ↔ ∃ z ∈ C, t z.1 = u := by
    simp only [D,C,Finset.mem_image,fin.mem_toFinset]
  refine ⟨D,timesMem,?_,?_⟩
  · let code (z : Point × Bool) := (t z.1,z.2)
    have maps (z : Point × Bool) (hz : z ∈ fin.toFinset) :
        code z ∈ D.product (Finset.univ : Finset Bool) :=
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz,Finset.mem_univ _⟩
    have distinct : Set.InjOn code (fin.toFinset : Set (Point × Bool)) := by
      intro x hx y hy eq
      have xBoundary := corner_is_boundary hf hg W x (fin.mem_toFinset.mp hx)
      have yBoundary := corner_is_boundary hf hg W y (fin.mem_toFinset.mp hy)
      exact Prod.ext (inj xBoundary yBoundary (congrArg Prod.fst eq)) (congrArg (fun p : ℝ × Bool => p.2) eq)
    calc
      sides (mosaic f g W) = fin.toFinset.card := Set.ncard_eq_toFinset_card _ fin
      _ ≤ (D.product (Finset.univ : Finset Bool)).card :=
        Finset.card_le_card_of_injOn code maps distinct
      _ = 2*D.card := by simp [Finset.card_product,Nat.mul_comm]
  · intro u hu
    obtain ⟨z,hz,eq⟩ := (timesMem u).mp hu
    obtain ⟨x,hx,edge⟩ := corner_has_edge hf hg W hz
    exact ⟨x,edge,(congrArg t hx).trans eq⟩

end Lax610153Proofs
