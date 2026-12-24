import Lax610153Proofs.CellLinked

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open scoped Classical

private def xSide (Q : Box ℝ) (x : ℝ) := x = Q.x.lo ∨ x = Q.x.hi
private def ySide (Q : Box ℝ) (y : ℝ) := y = Q.y.lo ∨ y = Q.y.hi

private theorem frontier_sides {Q : Box ℝ} {z : Point} :
    z ∈ frontier (boxSet Q) ↔ z ∈ boxSet Q ∧ (xSide Q z.1 ∨ ySide Q z.2) := by
  have closed : IsClosed (boxSet Q) := isClosed_Icc.prod isClosed_Icc
  rw [frontier, closed.closure_eq]
  have inner : interior (boxSet Q) = Set.Ioo Q.x.lo Q.x.hi ×ˢ Set.Ioo Q.y.lo Q.y.hi := by
    rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
  rw [inner]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    simp only [xSide,ySide]
    by_contra! away
    rcases away with ⟨⟨xl,xh⟩,⟨yl,yh⟩⟩
    exact h.2 ⟨⟨lt_of_le_of_ne h.1.1.1 xl.symm,lt_of_le_of_ne h.1.1.2 xh⟩,
      ⟨lt_of_le_of_ne h.1.2.1 yl.symm,lt_of_le_of_ne h.1.2.2 yh⟩⟩
  · rintro ⟨hz,side⟩
    refine ⟨hz,?_⟩
    intro hi
    rcases side with (xl | xh) | (yl | yh)
    · exact hi.1.1.ne xl.symm
    · exact hi.1.2.ne xh
    · exact hi.2.1.ne yl.symm
    · exact hi.2.2.ne yh

private theorem between_in_box {Q : Box ℝ} {x y : Point}
    (hx : x ∈ boxSet Q) (hy : y ∈ boxSet Q) :
    Set.uIcc x y ⊆ boxSet Q := by
  have eq : boxSet Q = Set.Icc (Q.x.lo,Q.y.lo) (Q.x.hi,Q.y.hi) := by
    ext z
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩,
      fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩⟩
  rw [eq] at hx hy ⊢
  exact Set.uIcc_subset_Icc hx hy

private theorem vertical_on_side {Q : Box ℝ} {x y : Point}
    (hx : x ∈ boxSet Q) (hy : y ∈ boxSet Q) (eq : x.1 = y.1) (side : xSide Q x.1) :
    Set.uIcc x y ⊆ frontier (boxSet Q) := by
  intro z hz
  have bounds : min x.1 y.1 ≤ z.1 ∧ z.1 ≤ max x.1 y.1 := ⟨hz.1.1,hz.2.1⟩
  rw [← eq,min_self,max_self] at bounds
  have same : z.1 = x.1 := le_antisymm bounds.2 bounds.1
  exact frontier_sides.mpr ⟨between_in_box hx hy hz,Or.inl (same.symm ▸ side)⟩

private theorem horizontal_on_side {Q : Box ℝ} {x y : Point}
    (hx : x ∈ boxSet Q) (hy : y ∈ boxSet Q) (eq : x.2 = y.2) (side : ySide Q x.2) :
    Set.uIcc x y ⊆ frontier (boxSet Q) := by
  intro z hz
  have bounds : min x.2 y.2 ≤ z.2 ∧ z.2 ≤ max x.2 y.2 := ⟨hz.1.2,hz.2.2⟩
  rw [← eq,min_self,max_self] at bounds
  have same : z.2 = x.2 := le_antisymm bounds.2 bounds.1
  exact frontier_sides.mpr ⟨between_in_box hx hy hz,Or.inr (same.symm ▸ side)⟩

private theorem perimeter_corner {Q : Box ℝ} (sz : proper Q) {x : Point}
    (hx : x ∈ frontier (boxSet Q)) :
    ∃ z ∈ boxSet Q, xSide Q z.1 ∧ ySide Q z.2 ∧
      (x.1 = z.1 ∨ x.2 = z.2) ∧ Set.uIcc x z ⊆ frontier (boxSet Q) := by
  obtain ⟨inQ,side⟩ := frontier_sides.mp hx
  rcases side with vertical | horizontal
  · let z : Point := (x.1,Q.y.lo)
    have hz : z ∈ boxSet Q := ⟨inQ.1,le_rfl,sz.2.le⟩
    exact ⟨z,hz,vertical,Or.inl rfl,Or.inl rfl,vertical_on_side inQ hz rfl vertical⟩
  · let z : Point := (Q.x.lo,x.2)
    have hz : z ∈ boxSet Q := ⟨⟨le_rfl,sz.1.le⟩,inQ.2⟩
    exact ⟨z,hz,Or.inl rfl,horizontal,Or.inr rfl,horizontal_on_side inQ hz rfl horizontal⟩

/-- Each endpoint can reach a corner along its own side. Two links
then join the corners, allowing degenerate links. -/
theorem perimeter_route {Q : Box ℝ} (sz : proper Q) {p q : Point}
    (hp : p ∈ frontier (boxSet Q)) (hq : q ∈ frontier (boxSet Q)) :
    ∃ m₁ m₂ m₃ : Point,
      (p.1 = m₁.1 ∨ p.2 = m₁.2) ∧ Set.uIcc p m₁ ⊆ frontier (boxSet Q) ∧
      (m₁.1 = m₂.1 ∨ m₁.2 = m₂.2) ∧ Set.uIcc m₁ m₂ ⊆ frontier (boxSet Q) ∧
      (m₂.1 = m₃.1 ∨ m₂.2 = m₃.2) ∧ Set.uIcc m₂ m₃ ⊆ frontier (boxSet Q) ∧
      (m₃.1 = q.1 ∨ m₃.2 = q.2) ∧ Set.uIcc m₃ q ⊆ frontier (boxSet Q) := by
  obtain ⟨a,ha,ax,ay,paxis,pa⟩ := perimeter_corner sz hp
  obtain ⟨b,hb,bx,by',qaxis,qb⟩ := perimeter_corner sz hq
  let m : Point := (b.1,a.2)
  have hm : m ∈ boxSet Q := ⟨hb.1,ha.2⟩
  refine ⟨a,m,b,paxis,pa,Or.inr rfl,horizontal_on_side ha hm rfl ay,
    Or.inl rfl,vertical_on_side hm hb rfl bx,qaxis.imp Eq.symm Eq.symm,?_⟩
  rwa [Set.uIcc_comm]

end Lax610153Proofs
