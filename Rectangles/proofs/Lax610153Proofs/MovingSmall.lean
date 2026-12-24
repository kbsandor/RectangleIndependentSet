import Lax610153.Pieces
import Lax610153Proofs.SmallSection
import Lax610153Proofs.BandFace
import Lax610153Proofs.SweepSlice

/-!
# A moving cut has at most two straight pieces
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Extensions
open Lax610153.Sectors Lax610153.Patterns Lax610153.Shapes Lax610153.Sweeps Lax610153.Pieces

private theorem face_piece {l r q : Point} (pos : 0 ≤ l.1 ∧ 0 ≤ l.2) (hl : l ≤ q) (hr : q ≤ r)
    (o : Point) (a : Dir) (v : Bool) :
    ∃ A : Finset Segment, A.card ≤ 1 ∧
      Covers (chart o a ⁻¹' (interior (band l r) ∩ face q v)) A := by
  by_cases any : (interior (band l r) ∩ face q v).Nonempty
  · obtain ⟨b, t, bt, interiorFace, bounded⟩ := face_interval pos hl hr v any
    obtain ⟨s, cover, strict⟩ := chart_piece (v := v) o a (coord q v) bt
    refine ⟨{s}, by simp, ?_, ?_⟩
    · intro z hz
      have fixed : coord (chart o a z) v = coord q v := hz.2.1
      exact ⟨s, Finset.mem_singleton_self s, cover z fixed (bounded _ hz)⟩
    · intro e he y hy
      have eq := Finset.mem_singleton.mp he
      subst e
      obtain ⟨u, hu, coord_eq⟩ := strict y hy
      change chart o a (along s y) ∈ interior (band l r) ∩ face q v
      rw [coord_eq]
      exact interiorFace u hu
  · exact ⟨∅, by simp, fun z hz => (any ⟨chart o a z, hz⟩).elim, by simp⟩

theorem moving_small {l r : Point} (pos : 0 ≤ l.1 ∧ 0 ≤ l.2) (le : l ≤ r)
    (o : Point) (a : Dir) (f : ℝ ≃o ℝ) (t : ℝ) : small (moving o a l r f t) := by
  classical
  obtain ⟨_, bounds, _⟩ := window_properties le f
  obtain ⟨A, aCard, aCover, aInside⟩ := face_piece pos (bounds t).1 (bounds t).2 o a true
  obtain ⟨B, bCard, bCover, bInside⟩ := face_piece pos (bounds t).1 (bounds t).2 o a false
  refine ⟨A ∪ B, (Finset.card_union_le A B).trans (Nat.add_le_add aCard bCard), ?_, ?_⟩
  · rintro z ⟨inside, first | second⟩
    · obtain ⟨s, hs, hit⟩ := aCover z ⟨inside, first⟩
      exact ⟨s, Finset.mem_union_left B hs, hit⟩
    · obtain ⟨s, hs, hit⟩ := bCover z ⟨inside, second⟩
      exact ⟨s, Finset.mem_union_right A hs, hit⟩
  · intro s hs y hy
    rcases Finset.mem_union.mp hs with hA | hB
    · obtain ⟨inside, first⟩ := aInside s hA y hy
      exact ⟨inside, Or.inl first⟩
    · obtain ⟨inside, second⟩ := bInside s hB y hy
      exact ⟨inside, Or.inr second⟩

end Lax610153Proofs
