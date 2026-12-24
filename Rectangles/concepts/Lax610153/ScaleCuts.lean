import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
---
title: Combining cuts across scales
type: definition
---
The entries of q count the description size at each scale, including
the initial frame. The entries of p count charged prefixes, one batch
per scale. The terminal correction costs no segments. Here L is the
threshold ratio and K bounds the local complexity in a group of tiles.
-/
namespace Lax610153.ScaleCuts

def weighted (d x : List ℕ) : ℕ := (List.zipWith (· * ·) d x).sum

/-- Each prefix uses L² marks. The memory counts earlier corners.
The next scale has at most two groups per row. -/
def Quotas (L K : ℕ) : ℕ → List ℕ → List ℕ → Prop
  | _, [_], [0] => True
  | a, q :: r :: qs, p :: ps =>
    L^2 * p ≤ a + 2*r ∧ Quotas L K (a + 8*K^2*(2*q+p)) (r :: qs) ps
  | _, _, _ => False

/-- Row exceptions, free segments hitting group boundaries, and
exceptions at chosen prefixes. No row cost is paid at the frame. -/
def loss (K : ℕ) (q d p : List ℕ) (boundary : ℕ) : ℕ :=
  4 * q.tail.sum + boundary + K * weighted d p

end Lax610153.ScaleCuts
