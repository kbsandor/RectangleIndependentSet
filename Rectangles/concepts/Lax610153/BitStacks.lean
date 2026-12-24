import Lax610153.BitTree

/-!
---
title: Binary stack programs
type: definition
---
A fixed four-stack machine has push, pop and two tests of the top of a
stack. A finite syntax tree specifies the control flow. The execution
relation counts each push, pop and test, including the terminating test
of an iteration.
-/
namespace Lax610153.BitStacks

open Lax610153.BitTree

inductive Stack where
  | main
  | left
  | right
  | count
  deriving DecidableEq, Repr

abbrev Config := Stack → List Bool

def mkStackConfig (main left right count : List Bool) : Config
  | .main => main
  | .left => left
  | .right => right
  | .count => count

def initial (x : List Bool) : Config := mkStackConfig x [] [] []

def Config.set (s : Config) (r : Stack) (x : List Bool) : Config :=
  fun q => if q = r then x else s q

inductive Test where
  | nonempty
  | topTrue
  deriving DecidableEq, Repr

def Test.check (test : Test) : List Bool → Bool
  | [] => false
  | b :: _ => match test with
    | .nonempty => true
    | .topTrue => b

inductive Code where
  | skip
  | push (r : Stack) (b : Bool)
  | pop (r : Stack)
  | seq (first next : Code)
  | branch (r : Stack) (test : Test) (yes no : Code)
  | iterate (body : Code) (r : Stack) (test : Test) (next : Code)
  deriving Repr

/-- An iteration executes its body, tests a stack, and on success executes
the continuation before repeating. An empty pop has no execution. -/
inductive Runs : Code → Config → Config → ℕ → Prop where
  | skip (s : Config) : Runs .skip s s 0
  | push (s : Config) (r : Stack) (b : Bool) :
      Runs (.push r b) s (s.set r (b :: s r)) 1
  | pop {s : Config} {r : Stack} {b : Bool} {rest : List Bool} (h : s r = b :: rest) :
      Runs (.pop r) s (s.set r rest) 1
  | seq {first next : Code} {s mid out : Config} {i j : ℕ} :
      Runs first s mid i → Runs next mid out j → Runs (.seq first next) s out (i+j)
  | yes {r : Stack} {test : Test} {yes no : Code} {s out : Config} {i : ℕ} :
      test.check (s r) = true → Runs yes s out i → Runs (.branch r test yes no) s out (i+1)
  | no {r : Stack} {test : Test} {yes no : Code} {s out : Config} {i : ℕ} :
      test.check (s r) = false → Runs no s out i → Runs (.branch r test yes no) s out (i+1)
  | stop {body next : Code} {r : Stack} {test : Test} {s out : Config} {i : ℕ} :
      Runs body s out i → test.check (out r) = false → Runs (.iterate body r test next) s out (i+1)
  | more {body next : Code} {r : Stack} {test : Test} {s mid step out : Config} {i j k : ℕ} :
      Runs body s mid i → test.check (mid r) = true → Runs next mid step j →
      Runs (.iterate body r test next) step out k → Runs (.iterate body r test next) s out (i+j+k+1)

def moveBit (src dest : Stack) (b : Bool) : Code :=
  .seq (.pop src) (.push dest b)

def flipStack (src dest : Stack) : Code :=
  .iterate .skip src .nonempty (.branch src .topTrue (moveBit src dest true) (moveBit src dest false))

def clear (r : Stack) : Code :=
  .iterate .skip r .nonempty (.pop r)

def scanStep (dest : Stack) : Code :=
  .seq (.pop .count) (.branch .main .topTrue
    (.seq (moveBit .main dest true) (.seq (.push .count true) (.push .count true)))
    (moveBit .main dest false))

def scan (dest : Stack) : Code :=
  .seq (.push .count true) (.iterate .skip .count .nonempty (scanStep dest))

def dropTree : Code := .seq (scan .left) (clear .left)

def swapTrees : Code :=
  .seq (scan .left) (.seq (scan .right) (.seq (flipStack .left .main) (flipStack .right .main)))

def dupBit (b : Bool) : Code :=
  .seq (.pop .left) (.seq (.push .main b) (.push .right b))

def dupReverse : Code :=
  .iterate .skip .left .nonempty (.branch .left .topTrue (dupBit true) (dupBit false))

def copyTree : Code :=
  .seq (scan .left) (.seq dupReverse (.seq (flipStack .right .left) (flipStack .left .main)))

def loopBody (body : Code) : Code := .seq body (.pop .main)
def trueFlag : Code := .seq (.pop .main) (.seq (.pop .main) (.pop .main))
def loopScan (body : Code) : Code := .iterate (loopBody body) .main .topTrue trueFlag

def compile : Prog → Code
  | .skip => .skip
  | .zero => .seq dropTree (.push .main false)
  | .fst => .seq (.pop .main) (.seq swapTrees dropTree)
  | .snd => .seq (.pop .main) dropTree
  | .comp f g => .seq (compile f) (compile g)
  | .pair f g =>
    .seq copyTree (.seq (compile f) (.seq swapTrees (.seq (compile g) (.seq swapTrees (.push .main true)))))
  | .test c y n =>
    .seq copyTree (.seq (compile c)
      (.branch .main .topTrue (.seq dropTree (compile y)) (.seq dropTree (compile n))))
  | .loop body => .seq (loopScan (compile body)) (.pop .main)

end Lax610153.BitStacks

namespace Lax610153.BitStacks

/-- Interpret a post-tested loop using the same fuel accounting as its
primitive operations. One unit is reserved for each test. -/
def executeIteration (body next : ℕ → Config → Option (Config × ℕ))
    (r : Stack) (test : Test) (fuel : ℕ) (s : Config) : Option (Config × ℕ) :=
  match fuel with
  | 0 => none
  | remaining+1 => do
    let (mid, i) ← body remaining s
    if test.check (mid r) then
      let (step, j) ← next (remaining-i) mid
      let (out, k) ← executeIteration body next r test (remaining-i-j) step
      return (out, i+j+k+1)
    else
      return (mid, i+1)
termination_by fuel
decreasing_by omega

/-- Execute stack code with a budget for its primitive operations.
Sequencing itself carries no charge. -/
def execute (fuel : ℕ) (p : Code) (s : Config) : Option (Config × ℕ) :=
  match p with
  | .skip => some (s,0)
  | .push r b =>
    match fuel with
    | 0 => none
    | _+1 => some (s.set r (b :: s r),1)
  | .pop r =>
    match fuel, s r with
    | _+1, _ :: tail => some (s.set r tail,1)
    | _, _ => none
  | .seq first next => do
    let (mid, i) ← execute fuel first s
    let (out, j) ← execute (fuel-i) next mid
    return (out, i+j)
  | .branch r test yes no =>
    match fuel with
    | 0 => none
    | remaining+1 => do
      let (out, i) ← if test.check (s r) then execute remaining yes s else execute remaining no s
      return (out, i+1)
  | .iterate body r test next =>
    executeIteration (fun budget => execute budget body) (fun budget => execute budget next) r test fuel s
termination_by structural p

end Lax610153.BitStacks
