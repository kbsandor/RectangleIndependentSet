import Lax610153.Computing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
---
title: Representation lengths for binary data
type: definition
---
The length belongs to the represented value. A finite set can be
represented in any order, and its length sums the contribution of
each member exactly once.
-/

namespace Lax610153.CodeLength

open Lax610153.BitTree Lax610153.Computing

class Width (A : Type) where
  len : A → ℕ

export Width (len)

class Sized (A : Type) [Data A] [Width A] : Prop where
  exact_size : ∀ (a : A) (t : T), Rep a t → size t = len a

instance : Width T := ⟨size⟩
instance : Width Bool := ⟨fun b => size (flag b)⟩
instance : Width ℕ := ⟨fun n => 2*n+1⟩
instance (n : ℕ) : Width (Fin n) := ⟨fun i => 2*i.val+1⟩
instance : Width Bin := ⟨fun b => size (binary b.val)⟩

instance {A B : Type} [Width A] [Width B] : Width (A × B) :=
  ⟨fun u => 1 + len u.1 + len u.2⟩

instance {A : Type} [Width A] : Width (List A) :=
  ⟨fun l => 1 + (l.map fun a => 1 + len a).sum⟩

instance {A : Type} [Width A] : Width (Finset A) :=
  ⟨fun S => 1 + ∑ a ∈ S, (1 + len a)⟩

end Lax610153.CodeLength
