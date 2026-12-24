import Lax610153.Walks

/-!
---
title: Both arms of a required tooth
type: definition
---
A discarded tooth has at least one unsupported stroke. Its opposite
arm can still participate in the geometry. A represented tooth has
both actual event copies paired in the indicated system.
-/
namespace Lax610153.Required
open Lax610153.Groups Lax610153.Copies Lax610153.TimeRanges Lax610153.Panels Lax610153.Fragments
open Lax610153.Predecessor Lax610153.Extensions Lax610153.Sweeps Lax610153.Walks

variable {B : Cell}

def discarded (A : Source B) : Set Rod :=
  (fun w : Stroke => w.tip.rod) '' missed A.M A.E A.U

noncomputable def eventCopy (A : Source B) (R : Ranges) (C : Set Cell) (i : Rod) (w : Stroke) :=
  stamp R ((C,i),(A.m C).time w)

def represented (A : Source B) (R : Ranges) (P : Walks.System) (j : Rod) : Prop :=
  ∃ i ∈ A.M, i.label = j.label ∧ ∃ C ∈ A.U, ∃ K ∈ A.U,
    ∃ w ∈ carried A.M A.E C, ∃ u ∈ carried A.M A.E K,
      w.tip = ⟨j,true⟩ ∧ u.tip = ⟨j,false⟩ ∧
      P (eventCopy A R C i w) (eventCopy A R K i u)

end Lax610153.Required
