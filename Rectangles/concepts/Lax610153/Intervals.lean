import Lax610153.Required

/-!
---
title: Common pairings as intervals on spines
type: definition
---
Each common interval is stored once, from the positive bank to the
negative bank. Its parameter is the physical coordinate on the spine.
An interval can be a singleton. Subsequent restrictions used by a
single version are a separate operation.
-/
namespace Lax610153.Intervals
open Lax610153.Groups Lax610153.Ports Lax610153.Transfer Lax610153.Copies
open Lax610153.TimeRanges Lax610153.Predecessor Lax610153.Subdivision
open Lax610153.Refinement Lax610153.Schedules Lax610153.Transport

variable {B : Cell}

structure Arc where
  pos : Entry
  neg : Entry
  span : Set ℝ

def interval (W : Set ℝ) : Prop := ∃ l r, l ≤ r ∧ W = Set.Icc l r

structure ValidArc (A : Source B) (e : Arc) : Prop where
  hi : e.pos ∈ entries A.U A.P
  lo : e.neg ∈ entries A.U A.P
  axis : e.pos.2 = e.neg.2
  high : (physical e.pos).2 = true
  low : (physical e.neg).2 = false
  closed : interval e.span
  sub : e.span ⊆ interior (port e.pos.1 e.pos.2) ∩ interior (port e.neg.1 e.neg.2)

noncomputable def readAt (A : Source B) (R : Ranges) (i : Entry) (x : ℝ) : Tick :=
  stamp R (i,priorReading A i x)

def directed (A : Source B) (R : Ranges) (D : Set Arc) (a b : Tick) : Prop :=
  ∃ e ∈ D, ∃ x ∈ e.span, readAt A R e.pos x = a ∧ readAt A R e.neg x = b

structure Presentation (A : Source B) (R : Ranges) (P : Walks.System) (D : Set Arc) : Prop where
  finite : D.Finite
  valid : ∀ e ∈ D, ValidArc A e
  apart : ∀ e ∈ D, ∀ f ∈ D, e.pos.2 = f.pos.2 → e ≠ f → Disjoint e.span f.span
  graph : ∀ a b, P a b ↔ directed A R D a b ∨ directed A R D b a

variable {A : Source B} {N : Layout B}

abbrev Triple := (Arc × (Entry × Entry)) × (Entry × Entry)

def triples (G : Children.Family A N) (J : Entry × Entry → Set ℝ) (D : Set Arc) : Set Triple :=
  {z | z.1.1 ∈ D ∧ z.1.2 ∈ links G ∧ z.2 ∈ links G ∧
    z.1.1.pos = z.1.2.1 ∧ z.1.1.neg = z.2.1 ∧
    ((z.1.1.span ∩ J z.1.2) ∩ J z.2).Nonempty}

def trim (J : Entry × Entry → Set ℝ) (z : Triple) : Arc :=
  ⟨z.1.2.2,z.2.2,(z.1.1.span ∩ J z.1.2) ∩ J z.2⟩

def inherited (G : Children.Family A N) (J : Entry × Entry → Set ℝ) (D : Set Arc) :=
  trim J '' triples G J D

def added (G : Children.Family A N) (H : Entry → Set ℝ) (L : Entry × Entry → Set ℝ) :=
  (fun z => (⟨z.1,z.2,L z⟩ : Arc)) '' Live (meetings G H) L

end Lax610153.Intervals
