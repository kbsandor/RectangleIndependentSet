import Lax610153.BandRegions

/-!
---
title: Whole strips and their swept regions
type: definition
---
The index keeps two different strips distinct even if both sweep no
area. A row counts once irrespective of its two Boolean copies. A
prefix of either kind is read in its own event order.
-/
namespace Lax610153.WholeStrips
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Predecessor
open Lax610153.Strips Lax610153.CyclicStrip Lax610153.StripSchedule
open Lax610153.StripPrefixes Lax610153.PrefixOrder Lax610153.BandRegions
open Lax610153.Definitions

abbrev Index (s : ℕ) := Strip ⊕ Cycle s

variable {B : Cell} {m s : ℕ}

def members (X : Sheet m s) (v : Fin m) : Set (Index s) :=
  Sum.inl '' X.paths v ∪ Sum.inr '' (X.layers v).rings

def rows : Index s → ℕ
  | .inl u => u.len + 1
  | .inr c => c.len

def atRow : Index s → ℕ → Set Tick
  | .inl u, j => row u j
  | .inr c, j => c.row j '' c.base

def whole (i : Index s) (a : Tick) :=
  ∃ j < rows i, ∃ y ∈ atRow i j, y.1 = a.1

def readAt : Index s → ℝ → Tick → Prop
  | .inl u => pathReading u
  | .inr c => reading c

def zone (A : Source B) (i : Index s) : Region := sweep A (whole i)

def portion (A : Source B) (i : Index s) (t : ℝ) : Region := sweep A (readAt i t)

def between (A : Source B) (i : Index s) (t u : ℝ) : Region :=
  closure (portion A i u \ portion A i t)

end Lax610153.WholeStrips
