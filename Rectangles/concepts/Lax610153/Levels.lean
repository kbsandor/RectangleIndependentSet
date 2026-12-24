import Lax610153.Versions

/-!
---
title: Pairing systems across a list of thresholds
type: definition
---
Each transition either skips an empty stopped drawing or identifies
the geometric restart, interval transport, choices and actual losses.
The accumulated count is the sum of the current spine counts over
the requested thresholds. It excludes the initial empty frame.
-/
namespace Lax610153.Levels
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Extensions
open Lax610153.Transfer Lax610153.Predecessor Lax610153.Subdivision
open Lax610153.Update Lax610153.Versions Lax610153.Required

variable {ι α : Type} {S : ι → Segment} {B : Cell} {m s : ℕ}

structure Level (S : ι → Segment) (B : Cell) (m s : ℕ) where
  q : State ι
  A : Source B
  book : Record A m s
  recorded : Recorded S B q A.D
  ready : Initial A book ∨ A.M.Nonempty

/-- The word and block tests may depend on all the geometry and on the
version lengths and omission choices. They are not supplied by the level. -/
abbrev Policy (S : ι → Segment) (B : Cell) (m s : ℕ) (α : Type) :=
  ∀ h : Level S B m s, ℕ → ∀ N : Layout B, Children.Family h.A N →
    (Entry → Set ℝ) → (Entry × Entry → Set ℝ) → (Entry × Entry → Set ℝ) → Windows m s α

noncomputable def missing (h : Level S B m s) (v : Fin m) :=
  {j ∈ h.A.D \ h.A.M | ¬represented h.A h.book.R (h.book.U v) j}.ncard

variable [DecidableEq ι] [LinearOrder α]

structure Advance (g : Rules ι) (policy : Policy S B m s α)
    (h : Level S B m s) (d : ℕ) (k : Level S B m s) : Prop where
  path : Relation.ReflTransGen (Step S B g d) h.q k.q
  stop : Stopped S B g d k.q
  keeps : h.A.D ⊆ k.A.D
  marks : h.A.M ⊆ k.A.M
  teeth : Rod.bar '' (k.A.D \ k.A.M) =
      Rod.bar '' (h.A.D \ h.A.M) ∪ S '' ((h.q.free : Set ι) \ (k.q.free : Set ι))
  result : (h = k ∧ Initial h.A h.book) ∨
    (∃ (N : Layout B) (G : Children.Family h.A N) (H : Entry → Set ℝ)
      (J L : Entry × Entry → Set ℝ), GeometricStep S k.q d G k.A H J L ∧
      Progress h.q k.q G H J L h.book k.book ∧
      Nonempty (Selection (policy h d N G H J L) G H J L h.book k.book))

inductive Run (g : Rules ι) (policy : Policy S B m s α) :
    Level S B m s → List ℕ → Level S B m s → ℕ → Prop
  | nil (h) : Run g policy h [] h 0
  | cons {h k t d ds total} : Advance g policy h d k → Run g policy k ds t total →
      Run g policy h (d :: ds) t (k.A.M.ncard + total)

end Lax610153.Levels
