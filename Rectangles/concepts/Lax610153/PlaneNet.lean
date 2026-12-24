import Lax610153.GridIndex
import Mathlib.Logic.Relation

/-!
---
title: Finite boundaries and faces of a grid drawing
type: definition
---
Vertices and lower left corners of cells both use integer coordinates.
A drawing is an undirected finite set of unit grid edges. A crossing
between two neighboring cells is free if the shared side is absent.
-/
noncomputable section
namespace Lax610153.PlaneNet
open Lax610153.CellGrid Lax610153.GridIndex Lax610153.Definitions
open scoped Classical

abbrev Net := Site → Site → Prop

def west (p : Site) : Site := (p.1-1,p.2)
def south (p : Site) : Site := (p.1,p.2-1)

def support (H : Net) : Set Site := {p | ∃ q, H p q}

structure Drawing (H : Net) : Prop where
  sym : ∀ {p q}, H p q → H q p
  unit : ∀ {p q}, H p q → neighbor p q
  fin : (support H).Finite

def evenAt (H : Net) (p : Site) : Prop :=
  (H p (east p) ↔ H p (west p)) ↔ (H p (north p) ↔ H p (south p))

def twoAt (H : Net) (p : Site) : Prop :=
  ∃ a b, a ≠ b ∧ ∀ u, H p u ↔ u = a ∨ u = b

def connected (H : Net) : Prop :=
  ∀ p ∈ support H, ∀ q ∈ support H, Relation.ReflTransGen H p q

def robust (H : Net) : Prop :=
  ∀ v, ∀ p ∈ support H, ∀ q ∈ support H, p ≠ v → q ≠ v →
    Relation.ReflTransGen (fun x y => H x y ∧ x ≠ v ∧ y ≠ v) p q

def cycle (H : Net) : Prop :=
  Drawing H ∧ (support H).Nonempty ∧ connected H ∧ ∀ p ∈ support H, twoAt H p

def lines (f g : ℤ → ℝ) (H : Net) : Region :=
  {z | ∃ p q, H p q ∧ z ∈ Set.uIcc (node f g p) (node f g q)}

def traceNet (f g : ℤ → ℝ) (K : Region) : Net :=
  fun p q => neighbor p q ∧ Set.uIcc (node f g p) (node f g q) ⊆ K

def cross (H : Net) (x y : Site) : Prop :=
  (east x = y ∧ H y (north y)) ∨ (north x = y ∧ H y (east y)) ∨
  (east y = x ∧ H x (north x)) ∨ (north y = x ∧ H x (east x))

def uncut (H : Net) (x y : Site) : Prop := neighbor x y ∧ ¬ cross H x y

def chamber (H : Net) (C : Finset Site) : Prop :=
  C.Nonempty ∧ (∀ p ∈ C, ∀ q ∈ C, Relation.ReflTransGen (uncut H) p q) ∧
  ∀ p ∈ C, ∀ q, uncut H p q → q ∈ C

end Lax610153.PlaneNet
