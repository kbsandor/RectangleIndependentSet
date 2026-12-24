import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.Field.Rat

/-!
---
title: Endpoint ranking
type: definition
---
At each rational coordinate, order ends before starts if touching is
allowed, and starts before ends otherwise. The input index resolves the
remaining ties. The rank on each axis counts the strictly smaller keys.
-/

namespace Lax610153.Ranking

abbrev Key := ℚ ×ₗ (ℕ ×ₗ ℕ)

def startKey (allowTouch : Bool) (x : ℚ) (id : ℕ) : Key :=
  toLex (x, toLex ((if allowTouch then 1 else 0), id))

def endKey (allowTouch : Bool) (x : ℚ) (id : ℕ) : Key :=
  toLex (x, toLex ((if allowTouch then 0 else 1), id))

def separates (allowTouch : Bool) (hi lo : ℚ) : Prop :=
  if allowTouch then hi ≤ lo else hi < lo

/-- Zero-based rank in a finite ordered set. -/
def rank {α : Type*} [LinearOrder α] (s : Finset α) (a : α) : ℕ :=
  (s.filter (fun x => x < a)).card

structure Interval (α : Type*) where
  lo : α
  hi : α

structure Box (α : Type*) where
  x : Interval α
  y : Interval α

def axisKeys {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ) : Finset Key :=
  (Finset.univ.image fun i : Fin n => startKey a (p i).lo i.val) ∪
  (Finset.univ.image fun i : Fin n => endKey a (p i).hi i.val)

def rankAxis {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ) (i : Fin n) : Interval ℕ :=
  ⟨rank (axisKeys a p) (startKey a (p i).lo i.val),
   rank (axisKeys a p) (endKey a (p i).hi i.val)⟩

def rankBox {n : ℕ} (a : Bool) (R : Fin n → Box ℚ) (i : Fin n) : Box ℕ :=
  ⟨rankAxis a (fun j => (R j).x) i, rankAxis a (fun j => (R j).y) i⟩

def separatedBy {α : Type*} (before : α → α → Prop) (A B : Box α) : Prop :=
  before A.x.hi B.x.lo ∨ before B.x.hi A.x.lo ∨
  before A.y.hi B.y.lo ∨ before B.y.hi A.y.lo

def endpoint {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ) (u : Fin n × Bool) : ℕ :=
  if u.2 then (rankAxis a p u.1).hi else (rankAxis a p u.1).lo

end Lax610153.Ranking
