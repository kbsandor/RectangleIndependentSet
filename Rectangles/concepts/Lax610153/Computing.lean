import Lax610153.BitTree
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Log

/-!
---
title: Binary representations and uniform computation
type: definition
---
A context describes a family of binary inputs and a common resource
bound. Its index is mathematical, never an input to a program.
A single finite program must work across the entire family. Unary
counters have their own encoding. A Bin is a binary magnitude.
-/
namespace Lax610153.Computing
open Lax610153.BitTree

def Bdd {I : Type} (b m : I → ℕ) : Prop := ∃ k : ℕ, ∀ i, m i ≤ (b i)^k

structure Ctx (I : Type) where
  base : I → ℕ
  tape : I → T
  two : ∀ i, 2 ≤ base i
  fits : Bdd base (fun i => size (tape i))

class Data (A : Type) where
  Rep : A → T → Prop

export Data (Rep)

instance : Data T := ⟨Eq⟩
instance : Data Bool := ⟨fun b t => flag b = t⟩

def unary : ℕ → T
  | 0 => .z
  | n+1 => .p .z (unary n)

instance : Data ℕ := ⟨fun n t => unary n = t⟩
instance (n : ℕ) : Data (Fin n) := ⟨fun i t => unary i.val = t⟩

structure Bin where
  val : ℕ
  deriving DecidableEq, Repr

def binary (n : ℕ) : T :=
  if h : n = 0 then .z
  else .p (flag (decide (n%2=1))) (binary (n/2))
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

instance : Data Bin := ⟨fun n t => binary n.val = t⟩

instance {A B : Type} [Data A] [Data B] : Data (A × B) :=
  ⟨fun u t => ∃ a b, Rep u.1 a ∧ Rep u.2 b ∧ t = .p a b⟩

def seqCode {A : Type} [Data A] : List A → T → Prop
  | [], t => t = .z
  | a::l, t => ∃ x y, Rep a x ∧ seqCode l y ∧ t = .p x y

instance {A : Type} [Data A] : Data (List A) := ⟨seqCode⟩

instance {A : Type} [Data A] : Data (Finset A) :=
  ⟨fun S t => ∃ l : List A, l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ S) ∧ seqCode l t⟩

variable {I J : Type} {A : I → Type} [∀ i, Data (A i)]

def Poly (c : Ctx I) (v : ∀ i, A i) : Prop :=
  ∃ (p : Prog) (k : ℕ), ∀ i, ∃ y, Rep (v i) y ∧ Eval p (c.tape i) y (c.base i ^ k)

def Small (c : Ctx I) (v : ∀ i, A i) : Prop :=
  ∃ k : ℕ, ∀ i y, Rep (v i) y → size y ≤ c.base i ^ k

structure Ext (c : Ctx I) (d : Ctx J) (r : J → I) : Prop where
  same : ∀ j, d.base j = c.base (r j)
  prev : Poly d (fun j => c.tape (r j))

end Lax610153.Computing

namespace Lax610153.Computing
open Lax610153.BitTree

def Scaled {I : Type} {A : I → Type} [∀ i, Data (A i)]
    (c : Ctx I) (factor : I → ℕ) (v : ∀ i, A i) : Prop :=
  ∃ (p : Prog) (k : ℕ), ∀ i, ∃ y, Rep (v i) y ∧ Eval p (c.tape i) y (factor i * c.base i ^ k)

end Lax610153.Computing

namespace Lax610153.Computing

def TestsEq {I : Type} (c : Ctx I) (A : I → Type)
    [∀ i, Data (A i)] [∀ i, DecidableEq (A i)] : Prop :=
  ∀ {J : Type} {d : Ctx J} {r : J → I} {x y : ∀ j, A (r j)},
    Ext c d r → Poly d x → Poly d y → Poly d (fun j => decide (x j = y j))

def Access {I : Type} (c : Ctx I) {A B : I → Type} [∀ i, Data (A i)]
    [∀ i, Data (B i)] (f : ∀ i, A i → B i) : Prop :=
  ∀ {J : Type} {d : Ctx J} {r : J → I} {x : ∀ j, A (r j)},
    Ext c d r → Poly d x → Poly d (fun j => f (r j) (x j))

end Lax610153.Computing
