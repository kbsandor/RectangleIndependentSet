import Lax610153.RowAccounting
import Lax610153Proofs.StripExhaustion
import Lax610153Proofs.TableDomains

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor
open Lax610153.Versions (Record)
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Paths
open Lax610153.Bands Lax610153.Strips Lax610153.StripFamily Lax610153.RowAccounting

/-- A path pairing is witnessed by two consecutive rows at a common
parameter, in either orientation of the edge. -/
theorem path_event {B : Cell} {A : Source B} {m s z : ℕ} {r : Record A m s}
    {M : Fin m → Layer s} {V : Fin m → Set Strip} (h : Lax610153.StripFamily.valid r M z)
    (til : rendered r M V) (v : Fin m) {a b : Tick} (edge : (M v).path a b) :
    ∃ u ∈ V v, ∃ t ∈ u.start, ∃ i < u.len,
      (u.route t i = a ∧ other (u.route t (i+1)) = b) ∨
      (u.route t i = b ∧ other (u.route t (i+1)) = a) := by
  let trace : ℕ → Tick
    | 0 => a
    | _ + 1 => other b
  have go : follows (M v).path 1 trace := by
    intro j hj
    have zero : j = 0 := by omega
    subst j
    change (M v).path a (other (other b))
    rwa [other_other]
  have ready := h.1 v
  have inside : trace 0 ∈ {x ∈ states r | ¬onRing (M v).rings x} :=
    ⟨pair_inside r _ _ (ready.sub _ _ edge), ready.away _ _ edge⟩
  have flip (x : Tick) (hx : x ∈ {x ∈ states r | ¬onRing (M v).rings x}) :
      other x ∈ {x ∈ states r | ¬onRing (M v).rings x} :=
    ⟨hx.1, hx.2⟩
  obtain ⟨u, hu, t, ht, i, within, same | reversed⟩ :=
    strip_exhaustion ready.paired (til v) flip inside go
  · have start : a = u.route t i := by
      simpa only [Nat.add_zero] using same 0 (by decide)
    have finish : other b = u.route t (i+1) := same 1 le_rfl
    exact ⟨u, hu, t, ht, i, by omega, Or.inl
      ⟨start.symm, (congrArg other finish.symm).trans (other_other b)⟩⟩
  · let j := u.len - (i+1)
    have start : a = other (u.route t (j+1)) := by
      have index : u.len - i = j+1 := by omega
      simpa only [Nat.add_zero, flipPath, index] using reversed 0 (by decide)
    have finish : other b = other (u.route t j) := reversed 1 le_rfl
    exact ⟨u, hu, t, ht, j, by omega, Or.inr
      ⟨(other_injective finish).symm, start.symm⟩⟩

end Lax610153Proofs
