import Lax610153.CellGrid
import Mathlib.Data.Fin.Basic

/-!
---
title: Four colors and the index of a clipped grid
type: definition
---
Use one unit of circulation for a transition from color 0 to
color 1 and minus one for the reverse transition. The index
sums the circulation around every occupied cell. Internal edges
cancel, including when components meet at an isolated vertex.
-/
noncomputable section
namespace Lax610153.GridIndex
open Lax610153.CellGrid
open scoped Classical

abbrev Color := Fin 4

def near (x y : Color) := x = y ∨ x + 1 = y ∨ y + 1 = x

def jump (x y : Color) : ℤ :=
  if x = 0 ∧ y = 1 then 1 else if x = 1 ∧ y = 0 then -1 else 0

def hor (W : Finset Site) (p : Site) := ¬ (p ∈ W ↔ (p.1,p.2-1) ∈ W)
def ver (W : Finset Site) (p : Site) := ¬ (p ∈ W ↔ (p.1-1,p.2) ∈ W)

def edge (W : Finset Site) (u v : Site) :=
  (hor W u ∧ v = east u) ∨ (hor W v ∧ u = east v) ∨
  (ver W u ∧ v = north u) ∨ (ver W v ∧ u = north v)

def circulation (W : Finset Site) (c : Site → Color) : ℤ :=
  let h := fun p => jump (c p) (c (east p))
  let v := fun p => jump (c p) (c (north p))
  ∑ p ∈ W, (h p + v (east p) - h (north p) - v p)

variable {α : Type} (G : α → α → Prop) (fixed : α → Prop) (label c : α → Color)

def compatible := (∀ x, fixed x → c x = label x) ∧
  ∀ x y, G x y → near (c x) (c y) ∧ (¬fixed x → ¬fixed y → c x = c y)

/-- Reachability through free vertices only. -/
def freeSteps (u v : α) :=
  Relation.ReflTransGen (fun x y => G x y ∧ ¬fixed x ∧ ¬fixed y) u v

def contact (x p : α) :=
  fixed p ∧ ∃ y, freeSteps G fixed x y ∧ G y p

/-- A direct prescribed pair or two attachments to one free component. -/
def joined (p q : α) :=
  (fixed p ∧ fixed q ∧ G p q) ∨
    ∃ x, ¬fixed x ∧ contact G fixed x p ∧ contact G fixed x q

end Lax610153.GridIndex
