import Lax610153.PlaneNet

namespace Lax610153Proofs

open Lax610153.CellGrid Lax610153.GridIndex Lax610153.PlaneNet

private def hEdge (H : Net) (x y : ℤ) : Prop := H (x,y) (east (x,y))
private def vEdge (H : Net) (x y : ℤ) : Prop := H (x,y) (north (x,y))

/-- The parity of the first k horizontal sides at and above the chosen
lower bound in column x. -/
private def rowParity (H : Net) (bottom : ℤ) : ℕ → ℤ → Prop
  | 0, _ => False
  | k+1, x => ¬ (rowParity H bottom k x ↔ hEdge H x (bottom + k))

private def shaded (H : Net) (bottom x y : ℤ) : Prop :=
  rowParity H bottom (y+1-bottom).toNat x

private theorem shaded_below (H : Net) {bottom x y : ℤ} (low : y < bottom) :
    ¬ shaded H bottom x y := by
  have zero : (y+1-bottom).toNat = 0 := by omega
  simp [shaded, zero, rowParity]

private theorem shaded_empty_column {H : Net} (bottom x y : ℤ)
    (empty : ∀ t, ¬ hEdge H x t) : ¬ shaded H bottom x y := by
  have rows (k : ℕ) : ¬ rowParity H bottom k x := by
    induction k with
    | zero => simp [rowParity]
    | succ k ih => simp [rowParity, ih, empty]
  exact rows _

private theorem shaded_horizontal {H : Net} {bottom : ℤ}
    (empty : ∀ x y, y < bottom → ¬ hEdge H x y) (x y : ℤ) :
    hEdge H x y ↔ ¬ (shaded H bottom x y ↔ shaded H bottom x (y-1)) := by
  by_cases low : y < bottom
  · have below := shaded_below H (x := x) low
    have previous := shaded_below H (x := x) (show y-1 < bottom by omega)
    simp [empty x y low, below, previous]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, y = bottom + (k : ℤ) :=
      ⟨(y-bottom).toNat, by omega⟩
    have curr : (bottom + (k : ℤ) + 1 - bottom).toNat = k+1 := by omega
    have prev : (bottom + (k : ℤ) - 1 + 1 - bottom).toNat = k := by omega
    simp only [shaded, curr, prev, rowParity]
    tauto

private theorem vertex_parity (a b c d e : Prop)
    (localParity : ((¬ (a ↔ b)) ↔ (¬ (c ↔ d))) ↔ (e ↔ ¬ (b ↔ d))) :
    e ↔ ¬ (a ↔ c) := by
  tauto

/-- Evenness at a vertex propagates the vertical parity relation from
the edge below it to the edge above it. -/
private theorem vertical_step {H : Net} (draw : Drawing H) (even : ∀ p, evenAt H p)
    {A : ℤ → ℤ → Prop}
    (horizontal : ∀ x y, hEdge H x y ↔ ¬ (A x y ↔ A x (y-1))) (x y : ℤ)
    (previous : vEdge H x (y-1) ↔ ¬ (A x (y-1) ↔ A (x-1) (y-1))) :
    vEdge H x y ↔ ¬ (A x y ↔ A (x-1) y) := by
  have westEdge : H (x,y) (west (x,y)) ↔ hEdge H (x-1) y := by
    change H (x,y) (x-1,y) ↔ H (x-1,y) (east (x-1,y))
    have endpt : east (x-1,y) = (x,y) := by simp [east]
    rw [endpt]
    exact ⟨draw.sym, draw.sym⟩
  have southEdge : H (x,y) (south (x,y)) ↔ vEdge H x (y-1) := by
    change H (x,y) (x,y-1) ↔ H (x,y-1) (north (x,y-1))
    have endpt : north (x,y-1) = (x,y) := by simp [north]
    rw [endpt]
    exact ⟨draw.sym, draw.sym⟩
  have localParity := even (x,y)
  change (hEdge H x y ↔ H (x,y) (west (x,y))) ↔
    (vEdge H x y ↔ H (x,y) (south (x,y))) at localParity
  rw [westEdge, southEdge, horizontal, horizontal, previous] at localParity
  exact vertex_parity _ _ _ _ _ localParity

private theorem shaded_vertical {H : Net} (draw : Drawing H) (even : ∀ p, evenAt H p)
    {bottom : ℤ} (empty : ∀ x y, y < bottom → ∀ q, ¬ H (x,y) q) (x y : ℤ) :
    vEdge H x y ↔ ¬ (shaded H bottom x y ↔ shaded H bottom (x-1) y) := by
  have horizontal := shaded_horizontal (fun x y low => empty x y low _)
  have below (t : ℤ) (low : t < bottom) :
      vEdge H x t ↔ ¬ (shaded H bottom x t ↔ shaded H bottom (x-1) t) := by
    have noEdge : ¬ vEdge H x t := empty x t low _
    simp [noEdge, shaded_below H (x := x) low, shaded_below H (x := x-1) low]
  refine Int.inductionOn' (motive := fun y =>
    vEdge H x y ↔ ¬ (shaded H bottom x y ↔ shaded H bottom (x-1) y))
    y (bottom-1) (below _ (by omega)) ?_ ?_
  · intro t _ ih
    exact vertical_step draw even horizontal x (t+1) (by simpa using ih)
  · intro t low _
    exact below _ (by omega)

/-- A finite undirected grid drawing with even degrees is the boundary
of the cells selected by horizontal crossing parity. -/
theorem fill_even {H : Net} (draw : Drawing H) (even : ∀ p, evenAt H p) :
    ∃ W : Finset Site, edge W = H := by
  classical
  obtain ⟨left, leftBound⟩ := (draw.fin.image (Prod.fst : Site → ℤ)).bddBelow
  obtain ⟨right, rightBound⟩ := (draw.fin.image (Prod.fst : Site → ℤ)).bddAbove
  obtain ⟨bottom, bottomBound⟩ := (draw.fin.image (Prod.snd : Site → ℤ)).bddBelow
  obtain ⟨top, topBound⟩ := (draw.fin.image (Prod.snd : Site → ℤ)).bddAbove
  have bounds {p q : Site} (hit : H p q) :
      (left ≤ p.1 ∧ p.1 ≤ right) ∧ (bottom ≤ p.2 ∧ p.2 ≤ top) := by
    have inSupport : p ∈ support H := ⟨q, hit⟩
    exact ⟨⟨leftBound (Set.mem_image_of_mem _ inSupport),
        rightBound (Set.mem_image_of_mem _ inSupport)⟩,
      bottomBound (Set.mem_image_of_mem _ inSupport),
      topBound (Set.mem_image_of_mem _ inSupport)⟩
  have emptyBelow (x y : ℤ) (low : y < bottom) (q : Site) (hit : H (x,y) q) : False :=
    (not_le_of_gt low) (bounds hit).2.1
  have horizontal := shaded_horizontal (fun x y low => emptyBelow x y low _)
  have vertical := shaded_vertical draw even emptyBelow
  have noColumn (x y : ℤ) (outside : x < left ∨ right < x) : ¬ shaded H bottom x y := by
    refine shaded_empty_column bottom x y fun t hit => ?_
    have hx := (bounds hit).1
    exact outside.elim (fun low => (not_le_of_gt low) hx.1) (fun high => (not_le_of_gt high) hx.2)
  have noAbove (x y : ℤ) (high : top < y) : ¬ shaded H bottom x y := by
    have same (t : ℤ) : shaded H bottom t y ↔ shaded H bottom (t-1) y := by
      have noEdge : ¬ vEdge H t y := fun hit => (not_le_of_gt high) (bounds hit).2.2
      exact (vertical t y).not_left.mp noEdge
    refine Int.inductionOn' (motive := fun t => ¬ shaded H bottom t y)
      x (left-1) (noColumn _ _ (Or.inl (by omega))) ?_ ?_
    · intro t _ ih
      exact (same (t+1)).not.mpr (by simpa using ih)
    · intro t low _
      exact noColumn _ _ (Or.inl (by omega))
  let W := ((Finset.Icc left right) ×ˢ (Finset.Icc bottom top)).filter
    fun p => shaded H bottom p.1 p.2
  have mem (x y : ℤ) : (x,y) ∈ W ↔ shaded H bottom x y := by
    simp only [W, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    exact ⟨⟨le_of_not_gt (fun hx => noColumn x y (Or.inl hx) h),
      le_of_not_gt (fun hx => noColumn x y (Or.inr hx) h)⟩,
      le_of_not_gt (fun hy => shaded_below H hy h),
      le_of_not_gt (fun hy => noAbove x y hy h)⟩
  have horEq (p : Site) : hor W p ↔ H p (east p) := by
    rcases p with ⟨x,y⟩
    simpa only [hor, mem, hEdge] using (horizontal x y).symm
  have verEq (p : Site) : ver W p ↔ H p (north p) := by
    rcases p with ⟨x,y⟩
    simpa only [ver, mem, vEdge] using (vertical x y).symm
  refine ⟨W, ?_⟩
  funext p q
  apply propext
  simp only [edge, horEq, verEq]
  constructor
  · rintro (⟨hit, rfl⟩ | ⟨hit, rfl⟩ | ⟨hit, rfl⟩ | ⟨hit, rfl⟩)
    · exact hit
    · exact draw.sym hit
    · exact hit
    · exact draw.sym hit
  · intro hit
    rcases draw.unit hit with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hit, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hit, rfl⟩))
    · exact Or.inr (Or.inl ⟨draw.sym hit, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨draw.sym hit, rfl⟩))

end Lax610153Proofs
