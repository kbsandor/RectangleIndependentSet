import Lax610153.GridIndex
import Lax610153Proofs.GridFlux

namespace Lax610153Proofs

open Lax610153.CellGrid Lax610153.GridIndex

private def edgeStep (d : Bool) (x : Site) := if d then east x else north x

private def edgeBoundary (W : Finset Site) (d : Bool) (x : Site) :=
  if d then hor W x else ver W x

private theorem oriented_boundary {W : Finset Site} {d : Bool} {x : Site}
    (hx : edgeBoundary W d x) : edge W x (edgeStep d x) := by
  cases d
  · exact Or.inr (Or.inr (Or.inl ⟨hx, rfl⟩))
  · exact Or.inl ⟨hx, rfl⟩

private theorem edge_symmetric {W : Finset Site} {x y : Site} (h : edge W x y) :
    edge W y x := by
  unfold edge at *
  tauto

/-- Increasing grid directions give one encoding for an undirected side. -/
private theorem oriented_edge_unique {d e : Bool} {x y : Site}
    (same : (x = y ∧ edgeStep d x = edgeStep e y) ∨
      (x = edgeStep e y ∧ edgeStep d x = y)) : d = e ∧ x = y := by
  cases d <;> cases e <;>
    simp [edgeStep, east, north, Prod.ext_iff] at same ⊢ <;> omega

private theorem single_incidence {α : Type} [DecidableEq α] (W : Finset α)
    {x y : α} (different : ¬ (x ∈ W ↔ y ∈ W)) {charge : ℤ} (nonzero : charge ≠ 0) :
    (if x ∈ W then charge else 0) - (if y ∈ W then charge else 0) ≠ 0 := by
  by_cases hx : x ∈ W
  · have hy : y ∉ W := fun hy => different (iff_of_true hx hy)
    simpa only [if_pos hx, if_neg hy, sub_zero] using nonzero
  · have hy : y ∈ W := by
      by_contra no
      exact different (iff_of_false hx no)
    simpa only [if_neg hx, if_pos hy, zero_sub, neg_ne_zero] using nonzero

/-- Replacing all boundary jumps by a single charge preserves the flux.
The unique boundary edge has exactly one incidence in an occupied cell. -/
theorem single_jump (W : Finset Site) (c : Site → Color) (p q : Site)
    (e : edge W p q) (a : c p = 0) (b : c q = 1)
    (unique : ∀ x y, edge W x y → c x = 0 → c y = 1 → x = p ∧ y = q) :
    circulation W c ≠ 0 := by
  classical
  have location : ∃ d : Bool, ∃ z : Site, edgeBoundary W d z ∧
      ((z = p ∧ edgeStep d z = q) ∨ (z = q ∧ edgeStep d z = p)) := by
    rcases e with ⟨hp, hpq⟩ | ⟨hq, hqp⟩ | ⟨hp, hpq⟩ | ⟨hq, hqp⟩
    · exact ⟨true, p, hp, Or.inl ⟨rfl, hpq.symm⟩⟩
    · exact ⟨true, q, hq, Or.inr ⟨rfl, hqp.symm⟩⟩
    · exact ⟨false, p, hp, Or.inl ⟨rfl, hpq.symm⟩⟩
    · exact ⟨false, q, hq, Or.inr ⟨rfl, hqp.symm⟩⟩
  obtain ⟨d, z, boundary, ends⟩ := location
  let δ := jump (c z) (c (edgeStep d z))
  have δnz : δ ≠ 0 := by
    rcases ends with ⟨start, finish⟩ | ⟨start, finish⟩
    · dsimp only [δ]
      rw [start] at finish
      rw [start, finish, a, b]
      decide
    · dsimp only [δ]
      rw [start] at finish
      rw [start, finish, b, a]
      decide
  have located {x y : Site} (edgeXY : edge W x y) (nz : jump (c x) (c y) ≠ 0) :
      (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
    by_cases forward : c x = 0 ∧ c y = 1
    · exact Or.inl (unique x y edgeXY forward.1 forward.2)
    by_cases backward : c x = 1 ∧ c y = 0
    · exact Or.inr ((unique y x (edge_symmetric edgeXY) backward.2 backward.1).symm)
    exact (nz (by simp only [jump, forward, backward, if_false])).elim
  have key (b' : Bool) (x : Site) (bd : edgeBoundary W b' x)
      (nz : jump (c x) (c (edgeStep b' x)) ≠ 0) : b' = d ∧ x = z := by
    apply oriented_edge_unique
    rcases ends with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
      rcases located (oriented_boundary bd) nz with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hu.trans hs.symm, hv.trans ht.symm⟩
    · exact Or.inr ⟨hu.trans ht.symm, hv.trans hs.symm⟩
    · exact Or.inr ⟨hu.trans ht.symm, hv.trans hs.symm⟩
    · exact Or.inl ⟨hu.trans hs.symm, hv.trans ht.symm⟩
  let charge (e : Bool) (x : Site) := if e = d ∧ x = z then δ else 0
  have agreement (e : Bool) (x : Site) (bd : edgeBoundary W e x) :
      jump (c x) (c (edgeStep e x)) = charge e x := by
    by_cases onEdge : e = d ∧ x = z
    · rw [show charge e x = δ from if_pos onEdge, onEdge.1, onEdge.2]
    · rw [show charge e x = 0 from if_neg onEdge]
      exact Classical.not_not.mp (fun nonzero => onEdge (key e x bd nonzero))
  have flux : circulation W c = ∑ x ∈ W,
      (charge true x + charge false (east x) - charge true (north x) - charge false x) := by
    unfold circulation
    apply flux_congr W (fun x => jump (c x) (c (east x))) (fun x => jump (c x) (c (north x)))
      (charge true) (charge false) (fun _ => 0)
    · intro x hx
      change jump (c x) (c (edgeStep true x)) - charge true x = 0 - 0
      rw [agreement true x hx, sub_self, sub_self]
    · intro x hx
      change jump (c x) (c (edgeStep false x)) - charge false x = 0 - 0
      rw [agreement false x hx, sub_self, sub_self]
  have eastEq (x : Site) : east x = z ↔ x = (z.1 - 1, z.2) := by
    simp only [east, Prod.ext_iff]
    omega
  have northEq (x : Site) : north x = z ↔ x = (z.1, z.2 - 1) := by
    simp only [north, Prod.ext_iff]
    omega
  cases d
  · have oneTerm : circulation W c =
        (if (z.1 - 1, z.2) ∈ W then δ else 0) - (if z ∈ W then δ else 0) := by
      rw [flux]
      simp only [charge, Bool.true_eq_false, false_and, if_false, true_and, zero_add, sub_zero,
        eastEq, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    rw [oneTerm]
    change ver W z at boundary
    exact single_incidence W (fun eq => boundary eq.symm) δnz
  · have oneTerm : circulation W c =
        (if z ∈ W then δ else 0) - (if (z.1, z.2 - 1) ∈ W then δ else 0) := by
      rw [flux]
      simp only [charge, Bool.false_eq_true, false_and, if_false, true_and, add_zero, sub_zero,
        northEq, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    rw [oneTerm]
    change hor W z at boundary
    exact single_incidence W boundary δnz

end Lax610153Proofs
