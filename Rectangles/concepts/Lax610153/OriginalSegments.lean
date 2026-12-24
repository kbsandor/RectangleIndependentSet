import Lax610153.Spines

/-!
---
title: Rational input segments and contact conventions
type: definition
---
An input segment is horizontal or vertical, with a positive-length
rational projection and a rational supporting coordinate. The flag
`touch` permits endpoint contact by testing relative interiors.
-/

namespace Lax610153.OriginalSegments

open Lax610153.Definitions

structure Segment where
  vertical : Bool
  lo : ℚ
  hi : ℚ
  level : ℚ
  length_pos : lo < hi

def endpointLE (touch : Bool) (a b : ℚ) : Bool :=
  if touch then decide (a < b) else decide (a ≤ b)

def transverse (touch : Bool) (h v : Segment) : Bool :=
  (endpointLE touch h.lo v.level && endpointLE touch v.level h.hi) &&
    (endpointLE touch v.lo h.level && endpointLE touch h.level v.hi)

def conflict (touch : Bool) (a b : Segment) : Bool :=
  match a.vertical, b.vertical with
  | false, false | true, true =>
      decide (a.level = b.level) &&
        (endpointLE touch a.lo b.hi && endpointLE touch b.lo a.hi)
  | false, true => transverse touch a b
  | true, false => transverse touch b a

def compatible (touch : Bool) (a b : Segment) : Bool := !conflict touch a b

def projection (touch : Bool) (lo hi : ℝ) : Set ℝ :=
  if touch then Set.Ioo lo hi else Set.Icc lo hi

def locus (touch : Bool) (s : Segment) : Region :=
  if s.vertical then {(s.level : ℝ)} ×ˢ projection touch s.lo s.hi
  else projection touch s.lo s.hi ×ˢ {(s.level : ℝ)}

def first (s : Segment) : Point :=
  if s.vertical then (s.level,s.lo) else (s.lo,s.level)

def last (s : Segment) : Point :=
  if s.vertical then (s.level,s.hi) else (s.hi,s.level)

def toSpine (s : Segment) : Lax610153.Spines.Segment :=
  ⟨s.vertical, s.lo, s.hi, s.level, by exact_mod_cast s.length_pos⟩

end Lax610153.OriginalSegments
