import Lax610153.Sectors

/-!
---
title: Grouping tiles at mixed corners
type: definition
---
A corner is specified by its tile and the two signs pointing into
that tile. The exceptional tiles will be kept separately. The
remaining groups are connected by paired corners inside the good set.
-/

namespace Lax610153.Groups
open Lax610153.Definitions Lax610153.Ranking Lax610153.Extensions
open Lax610153.Sectors Lax610153.Mixed

abbrev Cell := Box ℝ
abbrev Incidence := Cell × Dir

def chain {α : Type} (G : Set α) (A : α → α → Prop) (R : α) : Set α :=
  {Q | Q ∈ G ∧ Relation.ReflTransGen (fun x y => x ∈ G ∧ y ∈ G ∧ A x y) R Q}

def chains {α : Type} (G : Set α) (A : α → α → Prop) : Set (Set α) :=
  chain G A '' G

def Join (L : Cell → Labels) (R Q : Cell) : Prop :=
  R ≠ Q ∧ ∃ d e, MixedAt (L R) d ∧ MixedAt (L Q) e ∧ corner R d = corner Q e

def atSpine (M : Set Rod) (E : Set Stroke) (p : Point) : Prop :=
  ∃ w ∈ E, w.tip.rod ∈ M ∧ stopAt w = p

def Exceptional (B : Cell) (M : Set Rod) (E : Set Stroke) (L : Cell → Labels)
    (R : Cell) : Prop :=
  2 < mixed (L R) ∨ (∃ d a, corner R d = corner B a) ∨
    ∃ d, atSpine M E (corner R d)

def good (B : Cell) (M : Set Rod) (E : Set Stroke) (L : Cell → Labels)
    (F : Finset Cell) : Set Cell :=
  {R | R ∈ F ∧ ¬Exceptional B M E L R}

end Lax610153.Groups
