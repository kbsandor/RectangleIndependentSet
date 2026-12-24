import Lax610153.Drawing

/-!
---
title: A narrow corridor for direct isolation
type: definition
---
The enclosure fits strictly in its shell. The neck meets the
upper boundary of the parent along its top edge. The other seven
edges of their union make the cut.
-/
noncomputable section
namespace Lax610153.Corridors
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.LinkChains

structure Corridor where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  ab : a < b
  bc : b < c
  cd : c < d
  uv : u < v
  vw : v < w

variable (e : Corridor)
def base : Region := Set.Icc e.a e.d ×ˢ Set.Icc e.u e.v
def neck : Region := Set.Icc e.b e.c ×ˢ Set.Icc e.v e.w
def room : Region := base e ∪ neck e
def roof : Region := Set.Icc e.b e.c ×ˢ {e.w}

def bend : ℕ → Point
  | 0 => (e.b,e.w)
  | 1 => (e.b,e.v)
  | 2 => (e.a,e.v)
  | 3 => (e.a,e.u)
  | 4 => (e.d,e.u)
  | 5 => (e.d,e.v)
  | 6 => (e.c,e.v)
  | _ => (e.c,e.w)

def wall : Region := trace 7 (bend e)

end Lax610153.Corridors
