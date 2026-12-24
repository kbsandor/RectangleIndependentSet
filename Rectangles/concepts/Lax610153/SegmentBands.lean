import Lax610153.OriginalSegments
import Lax610153.Regions
import Mathlib.Data.Prod.Lex

/-!
---
title: Ranked bands for segment supports
type: definition
---
On each axis the finite events are projection endpoints and transverse
supports. The middle tier is shared by equal supporting coordinates.
The outer tiers order the endpoints according to the contact convention.
Consecutive ranks are four units apart, so the bands of radius one
leave room between all other events.
-/

namespace Lax610153.SegmentBands

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.OriginalSegments

abbrev EventKey := ℚ ×ₗ (ℕ ×ₗ ℕ)

def endpointKind (touch upper : Bool) : ℕ := if touch = upper then 0 else 2

def endpointKey (touch : Bool) {n : ℕ} (S : Fin n → Segment) (i : Fin n)
    (upper : Bool) : EventKey :=
  toLex ((if upper then (S i).hi else (S i).lo), toLex (endpointKind touch upper, i.val))

def supportKey (q : ℚ) : EventKey := toLex (q, toLex (1,0))

/-- The Boolean axis is false for the x-axis and true for the y-axis. -/
def events (touch : Bool) {n : ℕ} (S : Fin n → Segment) (v : Bool) : Finset EventKey :=
  Finset.univ.biUnion fun i =>
    if (S i).vertical = v then {endpointKey touch S i false, endpointKey touch S i true}
    else {supportKey (S i).level}

def eventRank (K : Finset EventKey) (a : EventKey) : ℕ :=
  4*(K.filter fun b => b < a).card

def endpointRank (touch : Bool) {n : ℕ} (S : Fin n → Segment) (i : Fin n) (upper : Bool) : ℝ :=
  eventRank (events touch S (S i).vertical) (endpointKey touch S i upper)

def loRank (touch : Bool) {n : ℕ} (S : Fin n → Segment) (i : Fin n) : ℝ :=
  endpointRank touch S i false

def hiRank (touch : Bool) {n : ℕ} (S : Fin n → Segment) (i : Fin n) : ℝ :=
  endpointRank touch S i true

def bandCenter (touch : Bool) {n : ℕ} (S : Fin n → Segment) (v : Bool) (q : ℚ) : ℝ :=
  eventRank (events touch S v) (supportKey q)

def band (touch : Bool) {n : ℕ} (S : Fin n → Segment) (v : Bool) (q : ℚ) : Set ℝ :=
  Set.Ioo (bandCenter touch S v q - 1) (bandCenter touch S v q + 1)

structure BandFunctions (touch : Bool) {n : ℕ} (S : Fin n → Segment)
    (F : Bool → ℚ → ℝ → ℝ) : Prop where
  mono : ∀ v q, Monotone (F v q)
  inside : ∀ v q x, F v q x ∈ band touch S v q

def constantBand (touch : Bool) {n : ℕ} (S : Fin n → Segment) (v : Bool) (q : ℚ) (_x : ℝ) : ℝ :=
  bandCenter touch S v q

def rankedInterval (touch : Bool) {n : ℕ} (S : Fin n → Segment) (i : Fin n) : Set ℝ :=
  Set.Icc (loRank touch S i) (hiRank touch S i)

def transverseInterval (touch : Bool) {n : ℕ} (S : Fin n → Segment)
    (F : Bool → ℚ → ℝ → ℝ) (i : Fin n) : Set ℝ :=
  Set.Icc (F (!(S i).vertical) (S i).level (loRank touch S i))
    (F (!(S i).vertical) (S i).level (hiRank touch S i))

def bandBox (touch : Bool) {n : ℕ} (S : Fin n → Segment)
    (F : Bool → ℚ → ℝ → ℝ) (i : Fin n) : Box ℝ :=
  let along : Interval ℝ := ⟨loRank touch S i, hiRank touch S i⟩
  let across : Interval ℝ := ⟨F (!(S i).vertical) (S i).level along.lo,
    F (!(S i).vertical) (S i).level along.hi⟩
  if (S i).vertical then ⟨across,along⟩ else ⟨along,across⟩

end Lax610153.SegmentBands
