import Lax610153.Tiling

/-!
---
title: Lines and contacts on rectangle sides
type: definition
---
A line of the drawing consists of one original rod and the extensions
from its two tips. The part not on the original rod can meet the old
drawing only at the stopping points. Coordinates are taken in the
direction of a test side and perpendicular to it.
-/

namespace Lax610153.Lines
open Lax610153.Definitions Lax610153.Spines Lax610153.Extensions

def axis (s : Segment) (p : Point) : ℝ := if s.vertical then p.2 else p.1

def normal (s : Segment) (p : Point) : ℝ := if s.vertical then p.1 else p.2

def onLine (s t : Segment) : Prop := t.vertical = s.vertical ∧ t.level = s.level

def extended (i : Rod) (E : Set Stroke) : Region :=
  points i.bar ∪ ⋃ w ∈ {w ∈ E | w.tip.rod = i}, ink w

def stops (i : Rod) (E : Set Stroke) : Region :=
  (fun w => ray w.tip w.len) '' {w ∈ E | w.tip.rod = i}

def endpoints (E : Set Stroke) : Region := (fun w => ray w.tip w.len) '' E

end Lax610153.Lines
