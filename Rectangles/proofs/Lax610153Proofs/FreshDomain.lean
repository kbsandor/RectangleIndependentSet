import Lax610153Proofs.TableDomains
import Lax610153Proofs.PairingIntervals
import Lax610153.BandMaps

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor Lax610153.Spines Lax610153.Combs
open Lax610153.Subdivision Lax610153.Children Lax610153.Transfer Lax610153.Refinement
open Lax610153.Update Lax610153.TimeRanges Lax610153.Walks Lax610153.Versions
open Lax610153.Intervals Lax610153.BandMaps

/-- The symmetric fresh pairing uses at most two departure bands per meeting. -/
theorem fresh_domain {B : Cell} {A T : Source B} {m s : ℕ} (r : Record T m s)
    {ι : Type} {S : ι → Segment} {q : State ι} {d : ℕ} {L : Layout B}
    {G : Lax610153.Children.Family A L} {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
    (step : GeometricStep S q d G T H J K)
    (sub : ∀ x y, fresh G H K r.R x y → r.P x y) :
    let P : Lax610153.Walks.System := fun x y => fresh G H K r.R x y ∨ fresh G H K r.R y x
    Paired P ∧ (∀ x y, P x y → r.P x y) ∧ domainCost P (2 * (meetings G H).ncard) := by
  intro P
  have included : ∀ x y, P x y → r.P x y := by
    rintro x y (h | h)
    · exact sub x y h
    · exact r.pairs.reverse y x (sub y x h)
  have paired : Paired P :=
    ⟨fun _ _ h => h.elim Or.inr Or.inl,
      ⟨fun x y z h k => r.pairs.matching.1 x y z (included x y h) (included x z k),
        fun x y z h k => r.pairs.matching.2 x y z (included y x h) (included z x k)⟩,
      fun x h => r.pairs.different x (included x x h)⟩
  obtain ⟨finite, size, valid, apart, graph⟩ := fresh_arcs step r.R
  have table : Presentation T r.R P (added G H K) :=
    ⟨finite, fun e he => (valid e he).1, apart, fun x y => or_congr (graph x y) (graph y x)⟩
  let freshRecord : Record T m s :=
    { R := r.R
      P := P
      D := added G H K
      U := fun _ _ _ => False
      X := fun _ _ _ => False
      range := r.range
      pairs := paired
      table := table
      returns := restricted_returns r.returns included
      version := fun _ => ⟨fun _ _ h => h,
        ⟨fun _ _ _ h _ => h.elim, fun _ _ _ h _ => h.elim⟩, fun _ h => h⟩
      sub := fun _ _ _ h => h.elim
      real := fun _ _ _ h => h.elim
      single := fun _ _ _ h => h
      bound := by
        intro x n W ne all
        obtain ⟨v, hv⟩ := ne
        exact (all v hv).elim }
  obtain ⟨F, ff, count, bands, cover⟩ := table_domains freshRecord
  have cardF : F.ncard ≤ 2 * (meetings G H).ncard :=
    count.trans (Nat.mul_le_mul_left 2 size)
  exact ⟨paired, included, F, ff, cardF, fun I hi => (bands I hi).1, Set.ext cover⟩

end Lax610153Proofs
