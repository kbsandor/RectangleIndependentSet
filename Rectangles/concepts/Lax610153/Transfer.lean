import Lax610153.PanelLemma

/-!
---
title: Overlay of ports on physical spine sides
type: definition
---
Keep a separate record for each panel and each of its designated
ports. Match only occurrences on the same marked rod and the same
physical side. Count overlaps of relative interiors.
-/

namespace Lax610153.Transfer
open Lax610153.Extensions Lax610153.Ports Lax610153.Groups Lax610153.Banks
open scoped Classical

abbrev Entry := Set Cell × Rod

def entries (U : Set (Set Cell)) (P : Set Cell → Set Rod) : Set Entry :=
  {z | z.1 ∈ U ∧ z.2 ∈ P z.1}

noncomputable def physical (z : Entry) : Rod × Bool :=
  (z.2, decide (∀ R ∈ z.1, positive z.2 R))

def overlaps (U : Set (Set Cell)) (P : Set Cell → Set Rod)
    (V : Set (Set Cell)) (Q : Set Cell → Set Rod) : Set (Entry × Entry) :=
  {z | z.1 ∈ entries U P ∧ z.2 ∈ entries V Q ∧ physical z.1 = physical z.2 ∧
    (interior (port z.1.1 z.1.2) ∩ interior (port z.2.1 z.2.2)).Nonempty}

open Lax610153.Panels Lax610153.Arms

def common (z : Entry × Entry) : Set ℝ :=
  interior (port z.1.1 z.1.2) ∩ interior (port z.2.1 z.2.2)

/-- Physical coordinates carried between these two ports by actual
arms of the old drawing. The two support tests concern the same arm. -/
def sites (M : Set Rod) (E : Set Stroke) (z : Entry × Entry) : Set ℝ :=
  {t ∈ common z | ∃ w ∈ E, w.tip.rod ∉ M ∧ w.tip.rod.bar.level = t ∧
    z.1.2.label = w.tip.rod.label ∧ physical z.1 = (z.1.2, w.tip.high) ∧
    ∃ x, AtBase M w.tip.rod x ∧ supported w.tip x (area z.1.1) ∧
      supported w.tip x (area z.2.1)}

/-- The closed hull of a finite subset of a line. Include singletons. -/
def Hull (S H : Set ℝ) : Prop :=
  S ⊆ H ∧ (H = ∅ ∨ ∃ l ∈ S, ∃ r ∈ S, l ≤ r ∧ H = Set.Icc l r)

end Lax610153.Transfer
