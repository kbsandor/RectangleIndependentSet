import Lax610153.Banks

/-!
---
title: Arms, bases and the two banks of an extended rod
type: definition
---
The spine parameter x is the coordinate of the base along the
assigned segment. The original arm omits the base and includes its
tip. The longer interval reaches the end of the extension. A bank
specifies the side of the line containing the tile interior.
-/

namespace Lax610153.Arms
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Extensions
open Lax610153.Regions Lax610153.Groups Lax610153.Patterns Lax610153.Sectors

def normalAxis (R : Cell) (v : Bool) : Interval ℝ := if v then R.x else R.y

def BankTile (R : Cell) (p : Point) (v a : Bool) : Prop :=
  p ∈ boxSet R ∧ edge (normalAxis R v) a = coord p v

def Faces (R : Cell) (i : Rod) : Prop :=
  ∃ a, edge (normalAxis R i.bar.vertical) a = i.bar.level

def affected (D M : Set Rod) (K : Set Cell) : Set Rod :=
  {i ∈ D \ M | ∃ R ∈ K, Faces R i}

def PathTo (x y : ℝ) (a : Bool) : Set ℝ :=
  if a then Set.Ioc x y else Set.Ico y x

def tipCoord (e : Tip) := if e.high then e.rod.bar.hi else e.rod.bar.lo

def arm (e : Tip) (x : ℝ) : Region :=
  along e.rod.bar '' PathTo x (tipCoord e) e.high

noncomputable def route (w : Stroke) (x : ℝ) : Set ℝ :=
  PathTo x (position w.tip w.len) w.tip.high

def AtBase (M : Set Rod) (i : Rod) (x : ℝ) : Prop := Base M i (along i.bar x)

def supported (e : Tip) (x : ℝ) (P : Region) : Prop :=
  arm e x ⊆ interior P ∧ ∀ a : Bool, Branch (frontier P) (along e.rod.bar x) (!e.rod.bar.vertical) a

end Lax610153.Arms
