import Lax610153.WindowTests
import Lax610153.Trimming

/-!
---
title: The preceding occurrence of a return phase
type: definition
---
At the positive-to-negative traversal, look back to the most
recent arrival with the same radius 3s word on the same outgoing
copy. Test all such repetitions. Extra cuts can affect only new
pairs. The formal pairing of a stored cycle need not drop them.
Choose the extension and integer numbering by the entire itinerary,
so equal spellings always use the same origin in a moving component.
-/
namespace Lax610153.ReturnTests
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Paths Lax610153.Groups
open Lax610153.ItineraryWindows Lax610153.Readings Lax610153.Traversals
open Lax610153.Orientation Lax610153.Returns Lax610153.Schedules Lax610153.Bands
open Lax610153.WindowTests Lax610153.Availability
open scoped Classical

def afterEdge (e : Edge) := other e.2

def repetition {α : Type} (P E : Walks.System) (s : ℕ) (name : Edge → α)
    (y : Edge) (n : ℕ) (x : Edge) : Prop :=
  0 < n ∧ E y.1 y.2 ∧ E x.1 x.2 ∧ sameCopy (afterEdge x) (afterEdge y) ∧
    readWord s (jump P E) name x 0 = readWord s (jump P E) name y 0 ∧
    journey P n (afterEdge x) (afterEdge y)

def nearest {α : Type} (P E : Walks.System) (s : ℕ) (name : Edge → α)
    (y : Edge) (n : ℕ) (x : Edge) : Prop :=
  repetition P E s name y n x ∧
    ∀ k e, repetition P E s name y k e → n ≤ k

def realizes (P : Walks.System) (n : ℕ) (key : Fin (n+1) → Set Cell × Bool)
    (h : ℝ ≃o ℝ) (num : ℝ → ℤ) :=
  piecewise h ∧ Numbering h num ∧ ∀ a, follows P n a → spelling n a = key →
    h (time (a 0)) = time (a n)

noncomputable def phase (P : Walks.System) (n : ℕ) (key : Fin (n+1) → Set Cell × Bool) :
    (ℝ ≃o ℝ) × (ℝ → ℤ) :=
  if ex : ∃ u : (ℝ ≃o ℝ) × (ℝ → ℤ), realizes P n key u.1 u.2 then ex.choose
  else (OrderIso.refl ℝ, fun _ => 0)

noncomputable def sample (P : Walks.System) (n : ℕ) (x : Edge) :=
  phase P n (spelling n (route P (afterEdge x)))

noncomputable def testIndex {α : Type} (P E : Walks.System) (s : ℕ) (name : Edge → α)
    (y : Edge) : Option ℤ :=
  if ex : ∃ z : ℕ × Edge, nearest P E s name y z.1 z.2 then
    let z := ex.choose
    let u := sample P z.1 z.2
    let t := time (afterEdge z.2)
    if u.1 t = t then none else some (u.2 t)
  else none

noncomputable def actualTests {α : Type} [Fintype α] {m : ℕ} (s : ℕ)
    (F E : Walks.System) (U : Systems m) (w : Tick → Fin m) (name : Fin m → Edge → α) :=
  checked s (readings F E U w) name
    (fun v => testIndex (prior F E U w v) (newly E w v) s (name v))

end Lax610153.ReturnTests
