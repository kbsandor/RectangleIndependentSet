import Lax610153.Drawing

/-!
---
title: Local boundary directions at an orthogonal cut
type: definition
---
A direction is an oriented horizontal or vertical half-line.
Only a sufficiently small initial interval is considered. The
two adjacent quadrants determine which regions contain it.
-/
noncomputable section
namespace Lax610153.BoundaryRays
open Lax610153.Definitions Lax610153.Regions Lax610153.LinkChains

def ray (p : Point) (vertical positive : Bool) (t : ℝ) : Point :=
  if vertical then (p.1,offset p.2 t positive) else (offset p.1 t positive,p.2)

def germ (P : Region) (p : Point) (v s : Bool) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, ray p v s t ∈ P

def side (P : Region) (p : Point) (v s a : Bool) :=
  if v then quadrant P p a s else quadrant P p s a

def changes (P : Region) (p : Point) (v s : Bool) :=
  ¬ (side P p v s true ↔ side P p v s false)

def vertices (l : ℕ) (x : ℕ → Point) : Set Point := {z | ∃ i ≤ l, x i = z}

end Lax610153.BoundaryRays
