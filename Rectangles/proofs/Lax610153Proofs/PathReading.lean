import Lax610153.StripPrefixes
import Lax610153Proofs.PathEvents

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor
open Lax610153.Versions (Record)
open Lax610153.TimeRanges Lax610153.Bands Lax610153.Strips
open Lax610153.StripSchedule Lax610153.StripPrefixes

private theorem path_reading_at {D : Set Tick} {P : Lax610153.Walks.System} {V : Set Strip}
    (til : Tiling D P V) {u : Strip} (hu : u ∈ V) {t : Tick} (ht : t ∈ u.start)
    {i : ℕ} (hi : i ≤ u.len) {a : Tick} (position : (u.route t i).1 = a.1) (z : ℝ) :
    pathReading u z a ↔ time t ≤ z := by
  constructor
  · rintro ⟨x, hx, before, j, hj, eq⟩
    have inside : u.route t i ∈ D := til.inside u hu i hi ⟨t, ht, rfl⟩
    obtain ⟨p, _, unique⟩ := til.rows _ inside
    have sameLocation : (u, j) = (u, i) :=
      (unique (u, j) ⟨⟨hu, hj⟩, x, hx, eq.trans position.symm⟩).trans
        (unique (u, i) ⟨⟨hu, hi⟩, t, ht, rfl⟩).symm
    have sameIndex : j = i := congrArg Prod.snd sameLocation
    subst j
    have sameTime : time (u.route x i) = time (u.route t i) :=
      congrArg Prod.snd (eq.trans position.symm)
    obtain ⟨clock, law, read⟩ := (til.valid u hu).transport i hi
    rw [read x hx, read t ht] at sameTime
    exact law.bij.1 sameTime ▸ before
  · exact fun before => ⟨t, ht, before, i, hi, position⟩

/-- The two banks of a path edge enter every prefix together because its
consecutive rows use the same initial parameter. -/
theorem path_together {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s}
    {X : Sheet m s} (present : presents r X) (v : Fin m) {a b : Tick}
    (e : (X.layers v).path a b) : ∃ u ∈ X.paths v, togetherAt (pathReading u) a b := by
  obtain ⟨u, hu, t, ht, i, hi, edges⟩ := path_event present.1 present.2 v e
  refine ⟨u, hu, ?_⟩
  have atPair (p q : ℕ) (hp : p ≤ u.len) (hq : q ≤ u.len)
      (posA : (u.route t p).1 = a.1) (posB : (u.route t q).1 = b.1) :
      togetherAt (pathReading u) a b := by
    have beforeA := path_reading_at (present.2 v) hu ht hp posA
    have beforeB := path_reading_at (present.2 v) hu ht hq posB
    exact ⟨⟨time t, (beforeA _).mpr le_rfl⟩, fun z => (beforeA z).trans (beforeB z).symm⟩
  rcases edges with ⟨start, finish⟩ | ⟨start, finish⟩
  · have endPos := congrArg Prod.fst finish
    exact atPair i (i+1) hi.le hi (congrArg Prod.fst start) endPos
  · have endPos := congrArg Prod.fst finish
    exact atPair (i+1) i hi hi.le endPos (congrArg Prod.fst start)

/-- All prefixes of a path strip are nested in the order of their time bounds. -/
theorem path_nested (u : Strip) (z t : ℝ) :
    (∀ a, pathReading u z a → pathReading u t a) ∨
    (∀ a, pathReading u t a → pathReading u z a) := by
  have mono {p q : ℝ} (le : p ≤ q) : ∀ a, pathReading u p a → pathReading u q a := by
    rintro _ ⟨x, hx, before, i, hi, atRow⟩
    exact ⟨x, hx, before.trans le, i, hi, atRow⟩
  exact (le_total z t).imp mono mono

end Lax610153Proofs
