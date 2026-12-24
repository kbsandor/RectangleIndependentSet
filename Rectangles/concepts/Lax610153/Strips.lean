import Lax610153.Bands

/-!
---
title: Path strips and their rows
type: definition
---
A row is directed by its outgoing copy, but the coverage and
uniqueness clauses concern points without a choice of copy. Every
index transports the first time interval by a clock. Each complete
path is read once in an orientation fixed by its spelling.
-/
namespace Lax610153.Strips
open Lax610153.TimeRanges Lax610153.Orientation Lax610153.Walks Lax610153.Groups
open Lax610153.Paths Lax610153.Bands Lax610153.Schedules

noncomputable def chosen (n : ℕ) (a : ℕ → Tick) : Prop :=
  WellOrderingRel (spelling n a) (spelling n (flipPath n a))

structure Strip where
  start : Set Tick
  len : ℕ
  route : Tick → ℕ → Tick

def row (u : Strip) (i : ℕ) := (fun x => u.route x i) '' u.start

structure Path (P : Walks.System) (u : Strip) : Prop where
  beginAt : ∀ x ∈ u.start, u.route x 0 = x
  trace : ∀ x ∈ u.start, complete P u.len (u.route x)
  orient : ∀ x ∈ u.start, chosen u.len (u.route x)
  interval : ∀ i ≤ u.len, Band (row u i)
  transport : ∀ i ≤ u.len, ∃ c, Clock c ∧ ∀ x ∈ u.start, time (u.route x i) = c (time x)

def lies (u : Strip) (i : ℕ) (z : Tick) := ∃ x ∈ u.start, (u.route x i).1 = z.1

def locations (U : Set Strip) := {p : Strip × ℕ | p.1 ∈ U ∧ p.2 ≤ p.1.len}

structure Tiling (D : Set Tick) (P : Walks.System) (U : Set Strip) : Prop where
  finite : U.Finite
  valid : ∀ u ∈ U, Path P u
  inside : ∀ u ∈ U, ∀ i ≤ u.len, row u i ⊆ D
  rows : ∀ z ∈ D, ∃! p : Strip × ℕ, p ∈ locations U ∧ lies p.1 p.2 z
  countable : (locations U).Finite

end Lax610153.Strips
