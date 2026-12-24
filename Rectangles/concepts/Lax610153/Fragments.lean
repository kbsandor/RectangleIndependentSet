import Lax610153.Arms

/-!
---
title: End contacts and arm exceptions
type: definition
---
An exit is a mixed corner with no other incident tile in the group.
Strokes index arms by their tip. The arm itself ends at the original
tip, before the added stroke. A protrusion has points in an open group
without being supported there.
-/

namespace Lax610153.Fragments
open Lax610153.Extensions Lax610153.Sectors Lax610153.Mixed Lax610153.Groups
open Lax610153.Orders Lax610153.Arms Lax610153.Panels

def exits (C : Set Cell) (L : Cell → Labels) : Set Incidence :=
  {z ∈ ends C L | ¬ ∃ Q ∈ C, z.1 ≠ Q ∧ ∃ a, corner z.1 z.2 = corner Q a}

def missed (M : Set Rod) (E : Set Stroke) (U : Set (Set Cell)) : Set Stroke :=
  {w ∈ E | w.tip.rod ∉ M ∧ ¬ ∃ x, AtBase M w.tip.rod x ∧
    ∃ C ∈ U, supported w.tip x (area C)}

def protrusions (M : Set Rod) (E : Set Stroke) (C : Set Cell) : Set Stroke :=
  {w ∈ E | w.tip.rod ∉ M ∧ ∃ x, AtBase M w.tip.rod x ∧
    (arm w.tip x ∩ interior (area C)).Nonempty ∧ ¬supported w.tip x (area C)}

end Lax610153.Fragments
