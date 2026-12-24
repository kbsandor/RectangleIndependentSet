import Lax610153.TriangleGrid

namespace Lax610153Proofs

open Lax610153.CellGrid Lax610153.TriangleGrid

/-- Every link is incident to two grid faces, both containing its two endpoints. -/
theorem link_faces {a b : ℤ} {e : Link} (he : e ∈ links a b) :
    firstFace e ∈ faces a b ∧ secondFace e ∈ faces a b ∧
      e.1 ∈ vertices (firstFace e) ∧ e.1 ∈ vertices (secondFace e) ∧
      otherEnd e ∈ vertices (firstFace e) ∧ otherEnd e ∈ vertices (secondFace e) := by
  obtain ⟨⟨x, y⟩, j⟩ := e
  simp only [links, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton] at he
  rcases he with (⟨⟨hx, hy⟩, rfl⟩ | ⟨⟨hx, hy⟩, rfl⟩) | ⟨⟨hx, hy⟩, rfl⟩ <;>
    simp [firstFace, secondFace, otherEnd, vertices, faces, east, north,
      Finset.mem_product, Finset.mem_Icc] <;> omega

private theorem board_coords {a b : ℤ} {p : Site} (hp : p ∈ board a b) :
    (1 ≤ p.1 ∧ p.1 ≤ a) ∧ (1 ≤ p.2 ∧ p.2 ≤ b) :=
  ⟨Finset.mem_Icc.mp (Finset.mem_product.mp hp).1,
    Finset.mem_Icc.mp (Finset.mem_product.mp hp).2⟩

private theorem through_east {a b : ℤ} {p : Site} (hp : p ∈ board a b) :
    sideLink p (east p) ∈ links a b ∧
      (sideLink p (east p)).1 = p ∧ otherEnd (sideLink p (east p)) = east p := by
  have inc : p.1 < p.1+1 := by omega
  have eq : sideLink p (east p) = (p, 2) := by
    simp [sideLink, east, inc.ne]
  rw [eq]
  obtain ⟨⟨xLow, xHigh⟩, ⟨yLow, yHigh⟩⟩ := board_coords hp
  have x : p.1 ∈ Finset.Icc 0 a := Finset.mem_Icc.mpr ⟨by omega, xHigh⟩
  have y : p.2 ∈ Finset.Icc 1 b := Finset.mem_Icc.mpr ⟨yLow, yHigh⟩
  have included : (p, 2) ∈ links a b := Finset.mem_union_right _
    (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨x, y⟩, Finset.mem_singleton_self _⟩)
  exact ⟨included, rfl, by simp [otherEnd]⟩

private theorem through_north {a b : ℤ} {p : Site} (hp : p ∈ board a b) :
    sideLink p (north p) ∈ links a b ∧
      (sideLink p (north p)).1 = p ∧ otherEnd (sideLink p (north p)) = north p := by
  have eq : sideLink p (north p) = (p, 1) := by
    simp [sideLink, north]
  rw [eq]
  obtain ⟨⟨xLow, xHigh⟩, ⟨yLow, yHigh⟩⟩ := board_coords hp
  have x : p.1 ∈ Finset.Icc 1 a := Finset.mem_Icc.mpr ⟨xLow, xHigh⟩
  have y : p.2 ∈ Finset.Icc 0 b := Finset.mem_Icc.mpr ⟨by omega, yHigh⟩
  have included : (p, 1) ∈ links a b := Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨x, y⟩, Finset.mem_singleton_self _⟩))
  exact ⟨included, rfl, by simp [otherEnd]⟩

private theorem side_link_symm (u v : Site) : sideLink u v = sideLink v u := by
  unfold sideLink
  rw [min_comm u.1 v.1, min_comm u.2 v.2]
  by_cases same : u.1 = v.1
  · simp [same]
  · simp [same, Ne.symm same]

/-- An original cell adjacency gives a side link with exactly the listed endpoints. -/
theorem side_link {a b : ℤ} {u v : Site} (hu : u ∈ board a b) (hv : v ∈ board a b)
    (hn : neighbor u v) :
    sideLink u v ∈ links a b ∧
      (((sideLink u v).1 = u ∧ otherEnd (sideLink u v) = v) ∨
        ((sideLink u v).1 = v ∧ otherEnd (sideLink u v) = u)) := by
  rcases hn with eq | eq | eq | eq
  · subst v
    obtain ⟨link, ends⟩ := through_east hu
    exact ⟨link, Or.inl ends⟩
  · subst v
    obtain ⟨link, ends⟩ := through_north hu
    exact ⟨link, Or.inl ends⟩
  · subst u
    rw [side_link_symm]
    obtain ⟨link, ends⟩ := through_east hv
    exact ⟨link, Or.inr ends⟩
  · subst u
    rw [side_link_symm]
    obtain ⟨link, ends⟩ := through_north hv
    exact ⟨link, Or.inr ends⟩

/-- Use the southeast half of an original cell's square as an incident face. -/
theorem cell_face {a b : ℤ} {p : Site} (hp : p ∈ board a b) :
    (p, false) ∈ faces a b ∧ p ∈ vertices (p, false) := by
  obtain ⟨⟨xLow, xHigh⟩, ⟨yLow, yHigh⟩⟩ := board_coords hp
  have hx : p.1 ∈ Finset.Icc 0 a := Finset.mem_Icc.mpr ⟨by omega, xHigh⟩
  have hy : p.2 ∈ Finset.Icc 0 b := Finset.mem_Icc.mpr ⟨by omega, yHigh⟩
  exact ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, Finset.mem_univ _⟩,
    by simp [vertices]⟩

end Lax610153Proofs
