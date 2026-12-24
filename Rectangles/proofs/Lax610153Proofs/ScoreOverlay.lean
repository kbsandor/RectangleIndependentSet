import Lax610153Proofs.PathLengths
import Lax610153Proofs.RowOverlay
import Lax610153Proofs.IndexTies

open scoped BigOperators

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor Lax610153.Versions
open Lax610153.Bands Lax610153.Strips Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Availability

/-- Refining by the rows of every version gives constant scores and
therefore a constant least maximizing version on both copies. -/
theorem score_overlay {B : Cell} {T : Source B} {m s : ℕ} (r : Record T m s)
    {F : Lax610153.Walks.System} {U : Systems m} {X : ListOfWalks m} {p : Scores m}
    {w : Tick → Fin m} (proj : Projects F) (pair : ∀ v, Paired (moved F (U v)))
    (len : Lengths F U X p w) (ties : ∀ v a, p v a = p (w a) a → w a ≤ v)
    (all : ∀ v k x y, 0 < k → journey (U v) k x y → X v x k)
    (V : Fin m → Set Strip) (til : ∀ v, Tiling (states r) (moved F (U v)) (V v)) :
    ∃ G, Split (states r) G ∧ G.ncard ≤ 24 * (∑ v, (locations (V v)).ncard) + 6 * T.U.ncard ∧
      ∀ x y, constantOn G x y → w x = w y ∧ w (other x) = w (other y) := by
  obtain ⟨G, split, count, rows⟩ := row_overlay r V (fun v => moved F (U v)) til
  have onRow (v : Fin m) {u : Strip} (hu : u ∈ V v) {i : ℕ} (hi : i ≤ u.len)
      {x y : Tick} (hx : x ∈ row u i) (hy : y ∈ row u i) :
      p v x = p v y ∧ p v (other x) = p v (other y) := by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have path := (til v).valid u hu
    have left := path_scores proj (pair v) len (all v) path a ha i hi
    have right := path_scores proj (pair v) len (all v) path b hb i hi
    exact ⟨left.1.trans right.1.symm, left.2.trans right.2.symm⟩
  refine ⟨G, split, count, ?_⟩
  rintro x y ⟨I, hI, hx, hy⟩
  have same (v : Fin m) : p v x = p v y ∧ p v (other x) = p v (other y) := by
    obtain ⟨u, hu, i, hi, on | opposite⟩ := rows I hI x hx y hy v
    · exact onRow v hu hi on.1 on.2
    · have backwards := onRow v hu hi opposite.1 opposite.2
      exact ⟨by simpa only [other_other] using backwards.2, backwards.1⟩
  exact ⟨same_winner len ties (fun v => (same v).1),
    same_winner len ties (fun v => (same v).2)⟩

end Lax610153Proofs
