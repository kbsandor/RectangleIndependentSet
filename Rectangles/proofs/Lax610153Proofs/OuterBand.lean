import Lax610153.TriangleGrid

namespace Lax610153Proofs
open Lax610153.CellGrid Lax610153.TriangleGrid

private theorem exterior_diagonal {a b x y : ℤ} (border : outside a b ((x,y),false)) :
    (x,y) ∉ board a b ∨ east (north (x,y)) ∉ board a b := by
  simp only [outside, board, Finset.mem_product, Finset.mem_Icc, north, east] at border ⊢
  omega

private theorem vertex_in_range {a b : ℤ} {t : Triangle} (ht : t ∈ faces a b) :
    (0 ≤ t.1.1 ∧ t.1.1 ≤ a) ∧ (0 ≤ t.1.2 ∧ t.1.2 ≤ b) := by
  simpa [faces, Finset.mem_product] using ht

/-- The exterior triangles are exactly those with a vertex outside the
original rectangle of cell centers. -/
theorem outside_iff {a b : ℤ} {t : Triangle} (ht : t ∈ faces a b) :
    outside a b t ↔ ∃ p ∈ vertices t, p ∉ board a b := by
  obtain ⟨⟨x,y⟩, upper⟩ := t
  constructor
  · intro border
    rcases exterior_diagonal (show outside a b ((x,y),false) from border) with low | high
    · exact ⟨(x,y), by simp [vertices], low⟩
    · exact ⟨east (north (x,y)), by simp [vertices], high⟩
  · rintro ⟨p, hp, away⟩
    by_contra border
    obtain ⟨xBounds,yBounds⟩ := vertex_in_range ht
    have properIndex : 1 ≤ x ∧ x + 1 ≤ a ∧ 1 ≤ y ∧ y + 1 ≤ b := by
      simp only [outside] at border
      dsimp at xBounds yBounds border
      omega
    cases upper <;>
      simp only [vertices, Bool.false_eq_true, if_false, if_true,
        Finset.mem_insert, Finset.mem_singleton] at hp <;>
      rcases hp with rfl | rfl | rfl <;>
      apply away <;>
      simp only [board, Finset.mem_product, Finset.mem_Icc, east, north] <;>
      omega

private theorem int_interval_step (P : ℤ → Prop) {l u : ℤ}
    (step : ∀ i, l < i → i ≤ u → (P i ↔ P (i-1))) :
    ∀ i, l ≤ i → i ≤ u → (P i ↔ P l) := by
  have fromLeft : ∀ k : ℕ, l + (k : ℤ) ≤ u → (P (l + (k : ℤ)) ↔ P l) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro bound
      rw [Nat.cast_succ] at bound ⊢
      have here := step (l + ((k : ℤ) + 1)) (by omega) bound
      rw [show l + ((k : ℤ) + 1) - 1 = l + (k : ℤ) by omega] at here
      exact here.trans (ih (by omega))
  intro i li iu
  have eq : l + ((i-l).toNat : ℤ) = i := by rw [Int.toNat_of_nonneg (by omega)]; omega
  simpa only [eq] using fromLeft (i-l).toNat (by rw [eq]; exact iu)

private theorem diagonal_color {a b : ℤ} {c : Triangle → Prop}
    (equal : ∀ e ∈ links a b, e ≠ seam →
      (e.1 ∉ board a b ∨ otherEnd e ∉ board a b) →
        (c (firstFace e) ↔ c (secondFace e)))
    {x y : ℤ} (hx : 0 ≤ x ∧ x ≤ a) (hy : 0 ≤ y ∧ y ≤ b)
    (border : outside a b ((x,y),false)) :
    c ((x,y),false) ↔ c ((x,y),true) := by
  let e : Link := ((x,y),0)
  have member : e ∈ links a b := by
    simp [e, links, Finset.mem_product, hx, hy]
  have notSeam : e ≠ seam := by
    intro eq
    have wrong : (0 : Fin 3) = 1 := congrArg Prod.snd eq
    exact (by decide : (0 : Fin 3) ≠ 1) wrong
  exact equal e member notSeam (exterior_diagonal border)

private theorem horizontal_exterior {a b : ℤ} {c : Triangle → Prop}
    (equal : ∀ e ∈ links a b, e ≠ seam →
      (e.1 ∉ board a b ∨ otherEnd e ∉ board a b) →
        (c (firstFace e) ↔ c (secondFace e)))
    {x y : ℤ} (hx : 1 ≤ x ∧ x ≤ a) (hy : 0 ≤ y ∧ y ≤ b)
    (border : y = 0 ∨ y = b) (safe : (x,y) ≠ (1,0)) :
    c ((x,y),false) ↔ c ((x-1,y),false) := by
  let e : Link := ((x,y),1)
  have member : e ∈ links a b := by
    simp [e, links, Finset.mem_product, hx, hy]
  have notSeam : e ≠ seam := fun eq => safe (congrArg Prod.fst eq)
  have outsideLink : e.1 ∉ board a b ∨ otherEnd e ∉ board a b := by
    change (x,y) ∉ board a b ∨ north (x,y) ∉ board a b
    simp only [board, Finset.mem_product, Finset.mem_Icc, north]
    omega
  have diagonal := diagonal_color equal (x := x) (y := y) ⟨by omega,hx.2⟩ hy
    (Or.inr (Or.inr border))
  exact diagonal.trans (equal e member notSeam outsideLink)

private theorem vertical_exterior {a b : ℤ} {c : Triangle → Prop}
    (equal : ∀ e ∈ links a b, e ≠ seam →
      (e.1 ∉ board a b ∨ otherEnd e ∉ board a b) →
        (c (firstFace e) ↔ c (secondFace e)))
    {x y : ℤ} (hx : 0 ≤ x ∧ x ≤ a) (hy : 1 ≤ y ∧ y ≤ b)
    (border : x = 0 ∨ x = a) :
    c ((x,y),false) ↔ c ((x,y-1),false) := by
  let e : Link := ((x,y),2)
  have member : e ∈ links a b := by
    simp [e, links, Finset.mem_product, hx, hy]
  have notSeam : e ≠ seam := by
    intro eq
    have wrong : (2 : Fin 3) = 1 := congrArg Prod.snd eq
    exact (by decide : (2 : Fin 3) ≠ 1) wrong
  have outsideLink : e.1 ∉ board a b ∨ otherEnd e ∉ board a b := by
    change (x,y) ∉ board a b ∨ east (x,y) ∉ board a b
    simp only [board, Finset.mem_product, Finset.mem_Icc, east]
    omega
  have bottomBorder : outside a b ((x,y-1),false) :=
    border.imp id Or.inl
  have diagonal := diagonal_color equal hx ⟨by omega,by omega⟩ bottomBorder
  exact (equal e member notSeam outsideLink).trans diagonal.symm

/-- Keeping the exterior links other than the seam connects the left,
top and right sides and then the rest of the bottom side. -/
theorem outer_band {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (c : Triangle → Prop)
    (equal : ∀ e ∈ links a b, e ≠ seam →
      (e.1 ∉ board a b ∨ otherEnd e ∉ board a b) →
        (c (firstFace e) ↔ c (secondFace e))) :
    ∀ t ∈ faces a b, outside a b t → (c t ↔ c ((0,0),false)) := by
  have left := int_interval_step (fun y => c ((0,y),false)) (l := 0) (u := b)
    (fun y pos high => vertical_exterior equal ⟨le_rfl,ha.le⟩ ⟨by omega,high⟩ (Or.inl rfl))
  have topChain := int_interval_step (fun x => c ((x,b),false)) (l := 0) (u := a)
    (fun x pos high => horizontal_exterior equal ⟨by omega,high⟩ ⟨hb.le,le_rfl⟩ (Or.inr rfl)
      (fun eq => hb.ne' (congrArg Prod.snd eq)))
  have top (x : ℤ) (lo : 0 ≤ x) (hi : x ≤ a) :
      c ((x,b),false) ↔ c ((0,0),false) :=
    (topChain x lo hi).trans (left b hb.le le_rfl)
  have rightChain := int_interval_step (fun y => c ((a,y),false)) (l := 0) (u := b)
    (fun y pos high => vertical_exterior equal ⟨ha.le,le_rfl⟩ ⟨by omega,high⟩ (Or.inr rfl))
  have right (y : ℤ) (lo : 0 ≤ y) (hi : y ≤ b) :
      c ((a,y),false) ↔ c ((0,0),false) :=
    (rightChain y lo hi).trans ((rightChain b hb.le le_rfl).symm.trans (top a ha.le le_rfl))
  have bottomChain := int_interval_step (fun x => c ((x,0),false)) (l := 1) (u := a)
    (fun x pos high => horizontal_exterior equal ⟨pos.le,high⟩ ⟨le_rfl,hb.le⟩ (Or.inl rfl)
      (fun eq => pos.ne' (congrArg Prod.fst eq)))
  have bottom (x : ℤ) (lo : 0 ≤ x) (hi : x ≤ a) :
      c ((x,0),false) ↔ c ((0,0),false) := by
    by_cases zero : x = 0
    · subst x
      exact Iff.rfl
    · exact (bottomChain x (by omega) hi).trans
        ((bottomChain a (by omega) le_rfl).symm.trans (right 0 le_rfl hb.le))
  rintro ⟨⟨x,y⟩,upper⟩ mem border
  obtain ⟨hx,hy⟩ := vertex_in_range mem
  change x = 0 ∨ x = a ∨ y = 0 ∨ y = b at border
  have normalized : c ((x,y),false) ↔ c ((0,0),false) := by
    rcases border with atLeft | atRight | atBottom | atTop
    · subst x
      exact left y hy.1 hy.2
    · subst x
      exact right y hy.1 hy.2
    · subst y
      exact bottom x hx.1 hx.2
    · subst y
      exact top x hx.1 hx.2
  cases upper
  · exact normalized
  · exact (diagonal_color equal hx hy (show outside a b ((x,y),false) from border)).symm.trans normalized

end Lax610153Proofs
