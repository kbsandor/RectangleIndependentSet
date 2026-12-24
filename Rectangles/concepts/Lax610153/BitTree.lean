import Mathlib.Data.Nat.Basic

/-!
---
title: Programs on binary prefix codes
type: definition
---
A leaf is one zero bit. A fork is one bit followed by the two codes.
A program is finite syntax. It has no arithmetic, lookup, comparison
or set instructions. A loop body returns a flag and a new value.
The time relation charges for full copying at the structural operations.
-/
namespace Lax610153.BitTree

inductive T where
  | z
  | p (a b : T)
  deriving DecidableEq, Repr

def bits : T → List Bool
  | .z => [false]
  | .p a b => true :: (bits a ++ bits b)

def size : T → ℕ
  | .z => 1
  | .p a b => 1 + size a + size b

def flag (b : Bool) : T := if b then .p .z .z else .z

inductive Prog where
  | skip
  | zero
  | fst
  | snd
  | comp (f g : Prog)
  | pair (f g : Prog)
  | test (c y n : Prog)
  | loop (body : Prog)
  deriving Repr

/-- Time is a budget. Only the two projections require a nonleaf.
A conditional is strict in the guard and runs just the selected branch. -/
inductive Eval : Prog → T → T → ℕ → Prop where
  | skip (x) : Eval .skip x x (size x + 1)
  | zero (x) : Eval .zero x .z (size x + 1)
  | fst (a b) : Eval .fst (.p a b) a (size a + size b + 2)
  | snd (a b) : Eval .snd (.p a b) b (size a + size b + 2)
  | comp {f g x y out i j} : Eval f x y i → Eval g y out j → Eval (.comp f g) x out (i+j+1)
  | pair {f g x a b i j} : Eval f x a i → Eval g x b j →
      Eval (.pair f g) x (.p a b) (i+j+size x+size a+size b+1)
  | yes {c y n x a b out i j} : Eval c x (.p a b) i → Eval y x out j →
      Eval (.test c y n) x out (i+j+size x+size (.p a b)+1)
  | no {c y n x out i j} : Eval c x .z i → Eval n x out j →
      Eval (.test c y n) x out (i+j+size x+size .z+1)
  | stop {f x out i} : Eval f x (.p .z out) i → Eval (.loop f) x out (i+1)
  | more {f x y out i j} : Eval f x (.p (.p .z .z) y) i → Eval (.loop f) y out j →
      Eval (.loop f) x out (i+j+1)
  | weaken {f x y i j} : Eval f x y i → i ≤ j → Eval f x y j

end Lax610153.BitTree
