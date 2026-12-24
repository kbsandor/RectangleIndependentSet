import Lax610153.CodedLevels
import Lax610153Proofs.SurvivingChain
import Lax610153Proofs.PeriodicCenter
import Lax610153Proofs.ReadingMatch
import Lax610153Proofs.ReadReturn

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Copies Lax610153.Bands Lax610153.Predecessor
open Lax610153.Traversals Lax610153.Readings Lax610153.WindowTests Lax610153.CodedLevels
open Lax610153.ReturnTests Lax610153.StripPolicy Lax610153.Availability Lax610153.Deletions
open Lax610153.Spines Lax610153.Combs Lax610153.Extensions Lax610153.Transfer Lax610153.Subdivision
open Lax610153.Update Lax610153.Required Lax610153.Levels Lax610153.Versions
open scoped Classical

variable {ι : Type} {S : ι → Segment} {B : Cell} {m s N k : ℕ}
variable {P F E : Lax610153.Walks.System} {U : Systems m} {w : Tick → Fin m}
variable {A T : Source B} {L : Layout B} {G : Lax610153.Children.Family A L}
variable {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
variable {α : Type} [Fintype α] {q t : State ι} {d : ℕ}

/-- Enumerate all new traversals of a surviving walk, in order
and with multiplicity. The words on the intervening partial
bijection at every deep centre are periodic. -/
theorem read_trace (hs : 0 < s)
    (dis : ∀ x y z, F x y → (E y z ∨ E z y) → False)
    (name : Fin m → Edge → α) (c : Lax610153.Deletions.Choice m s (Alphabet s α))
    (v : Fin m) (pm : PartialMatching (readings F E U w v)) :
    reads s (inserted F E U w (actualTests s F E U w name) c v)
      E (readings F E U w v) (name v) := by
  intro n a run V
  obtain ⟨b,clear,chain',idx⟩ :=
    surviving_chain (U := U) (v := v) (w := w) (name := name) (c := c)
      (ret := fun i => testIndex (prior F E U w i) (newly E w i) s (name i)) dis run
  exact ⟨b,periodic_center hs pm chain' clear,chain',idx⟩

/-- Every charged new traversal with a preceding occurrence in the
same phase is tested using the block of that actual return. -/
theorem cut_at_return (r : Record T m s)
    (name : Fin m → Edge → α) (c : Lax610153.Deletions.Choice m s (Alphabet s α))
    (v : Fin m) (p : Paired (prior F E U w v)) (q' : Paired (newly E w v))
    (sub : ∀ x y, prior F E U w v x y → r.P x y)
    {e d : Edge} {n : ℕ} (rep : repetition (prior F E U w v) (newly E w v) s (name v) d n e) :
    ∃ j a, nearest (prior F E U w v) (newly E w v) s (name v) d j a ∧ j ≤ n ∧
      let u := sample (prior F E U w v) j a
      Lax610153.Returns.Numbering u.1 u.2 ∧
      u.1 (time (afterEdge a)) = time (afterEdge d) ∧
      (crossing (actualTests s F E U w name) c v d.1 d.2 ↔
        time (afterEdge d) ∉ Lax610153.Returns.block u.1 u.2 s (c.shift v) (time (afterEdge a))) := by
  obtain ⟨j,a,h⟩ := nearest_exists rep
  obtain ⟨valid,eq⟩ := sample_valid r p sub h.1.2.2.2.2.2 h.1.2.2.2.1
  exact ⟨j,a,h,h.2 _ _ rep,valid.2.1,eq,actual_crossing r v name c p q' sub h⟩

end Lax610153Proofs
