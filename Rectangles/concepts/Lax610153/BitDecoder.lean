import Lax610153.Computing
import Lax610153.Definitions

/-!
---
title: Decoder for binary machine answers
type: definition
---
An answer is a tree whose list entries encode indices in unary.
The decoder checks the complete prefix code, each index bound,
and the absence of duplicate indices.
-/
namespace Lax610153.BitDecoder

open Lax610153.BitTree Lax610153.Definitions

/-- Parse a single prefix tree, leaving any following bits for the caller. -/
def parseTree : ℕ → List Bool → Option (T × List Bool)
  | 0, _ => none
  | _+1, [] => none
  | _+1, false :: xs => some (.z, xs)
  | fuel+1, true :: xs => do
    let (a, afterA) ← parseTree fuel xs
    let (b, afterB) ← parseTree fuel afterA
    return (.p a b, afterB)

def readUnary : T → Option ℕ
  | .z => some 0
  | .p .z tail => (readUnary tail).map Nat.succ
  | .p (.p _ _) _ => none

def readFamily (n : ℕ) : T → Option (Family n)
  | .z => some ∅
  | .p index tail => do
    let k ← readUnary index
    if hk : k < n then
      let s ← readFamily n tail
      let i : Fin n := ⟨k,hk⟩
      if i ∈ s then none else some (insert i s)
    else
      none

/-- Decode one complete machine answer at the given input size. -/
def decodeAnswer (n : ℕ) (xs : List Bool) : Option (Family n) :=
  match parseTree xs.length xs with
  | some (t, []) => readFamily n t
  | _ => none

end Lax610153.BitDecoder
