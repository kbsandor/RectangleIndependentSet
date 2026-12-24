import Lax610153.SweepCharges

/-!
---
title: Slabs and surviving segments at one scale
type: definition
---
The two families of exceptions have different index types. An assigned
rod may already be missing from a version. A free segment retains its
original index. Each bound counts the union over all whole strips and
selected cuts in this version.
-/
namespace Lax610153.Slabs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.Spines Lax610153.Extensions Lax610153.WholeStrips
open Lax610153.StripSchedule Lax610153.SweepCharges
open Lax610153.Versions (Record base)
open scoped Classical

variable {B : Cell} {ι : Type} {m s : ℕ} {A : Source B}

def eventAt (A : Source B) (X : Sheet m s) (v : Fin m) (p : Point) :=
  ∃ i ∈ members X v, p ∈ interior (zone A i) ∧ ∃ t, p ∈ frontier (portion A i t)

def samples (A : Source B) (X : Sheet m s) (v : Fin m) (M : Finset Point) :=
  (∀ p ∈ M, ∃ i ∈ members X v, p ∈ interior (zone A i)) ∧
    ∀ i ∈ members X v, ∀ x ∈ interior (zone A i),
      ∃! p, p ∈ M ∧ p ∈ connectedComponentIn (interior (zone A i)) x

structure Division (A : Source B) (X : Sheet m s) (v : Fin m) (G : ℕ)
    (M : Finset Point) (cuts : Index s → Finset ℝ) (V : Index s → Finset Region) : Prop where
  number : ∀ i ∈ members X v, (V i).card ≤ (cuts i).card + 1
  cover : ∀ i ∈ members X v, (⋃ T ∈ V i, T) = zone A i
  apart : ∀ i ∈ members X v, (V i : Set Region).PairwiseDisjoint interior
  geometry : ∀ i ∈ members X v, ∀ T ∈ V i,
    IsRegion T ∧ sides T ≤ 128 * ((s+1)*(base s)^m)^2
  limit : ∀ i ∈ members X v, ∀ T ∈ V i, (M.filter (· ∈ interior T)).card < G
  support : ∀ i ∈ members X v, ∀ t ∈ cuts i,
    ∃ p ∈ M, p ∈ interior (zone A i) ∧ p ∈ frontier (portion A i t)
  located : ∀ i ∈ members X v, ∀ e, followsCuts A cuts i e →
    ∃! T, T ∈ V i ∧ points e ⊆ interior T

def inOneSlab (X : Sheet m s) (v : Fin m) (V : Index s → Finset Region) (e : Segment) :=
  ∃! p : Index s × Region,
    p.1 ∈ members X v ∧ p.2 ∈ V p.1 ∧ points e ⊆ interior p.2

structure Losses (S : ι → Segment) (free : Finset ι) (d : ℕ)
    (r : Record A m s) (X : Sheet m s) (v : Fin m)
    (V : Index s → Finset Region) (cost : ℕ) (J : Finset Rod) (F : Finset ι) : Prop where
  assigned : J.card ≤ 2 * cost
  subset : F ⊆ free
  crossing : F.card ≤ 168*(d+2)*cost
  paired : ∀ j ∉ J, protectedAt r X v j → inOneSlab X v V j.bar
  unassigned : ∀ b ∈ free, b ∉ F → inOneSlab X v V (S b) ∧
    ∃ i ∈ members X v, ∃ j < rows i, points (S b) ⊆ interior (span A (atRow i j))

end Lax610153.Slabs
