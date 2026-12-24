import Lax610153.Panels

/-!
---
title: The side of a spine occupied by a group
type: definition
---
Use the full supporting line of a marked spine. A tile is on its
positive side when every transverse coordinate is at least the
supporting coordinate. The boundary is allowed on either side.
-/

namespace Lax610153.Banks
open Lax610153.Definitions Lax610153.Extensions Lax610153.Regions
open Lax610153.Groups Lax610153.Patterns

def positive (i : Rod) (R : Cell) : Prop :=
  ∀ p ∈ boxSet R, i.bar.level ≤ coord p i.bar.vertical

def negative (i : Rod) (R : Cell) : Prop :=
  ∀ p ∈ boxSet R, coord p i.bar.vertical ≤ i.bar.level

def splitSide (i : Rod) (R : Cell) : Prop := positive i R ∨ negative i R

end Lax610153.Banks
