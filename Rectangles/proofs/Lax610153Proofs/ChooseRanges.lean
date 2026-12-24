import Lax610153.TimeRanges
import Lax610153Proofs.ChildBounds

/-!
# Choose bounded time copies for each source and child
-/

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Extensions Lax610153.Ports Lax610153.Sweeps
open Lax610153.Slices Lax610153.Transfer Lax610153.Predecessor Lax610153.Subdivision
open Lax610153.Children Lax610153.TimeRanges

private theorem choose_ranges {U : Set (Set Cell)} {P : Set Cell → Set Rod}
    {W : Set Cell → Set Stroke} {m : Set Cell → Motion} {S : Entry → Set ℝ}
    (each : ∀ C ∈ U, ∃ a b : ℝ, a < b ∧
      (∀ w ∈ W C, (m C).time w ∈ Set.Ioo a b) ∧
      (∀ i ∈ P C, ∀ x ∈ S (C, i), (m C).readPort i x ∈ Set.Ioo a b) ∧
      (∀ t ∉ Set.Ioo a b, (m C).cutAt t = ∅) ∧ Nonempty (↥(P C) ↪ Bool)) :
    ∃ R, Within U P W m S R := by
  classical
  choose! lo hi bounds using each
  let index (z : Entry) : Bool :=
    if hc : z.1 ∈ U then
      if hp : z.2 ∈ P z.1 then Classical.choice (bounds z.1 hc).2.2.2.2 ⟨z.2, hp⟩ else false
    else false
  refine ⟨⟨lo, hi, index⟩,
    fun C hc => (bounds C hc).1,
    fun C hc => (bounds C hc).2.1,
    ?_, fun C hc => (bounds C hc).2.2.2.1, ?_⟩
  · rintro ⟨C, i⟩ ⟨hc, hi⟩ x hx
    exact (bounds C hc).2.2.1 i hi x hx
  · intro C hc i hi j hj same
    have sameIndex :
        Classical.choice (bounds C hc).2.2.2.2 ⟨i, hi⟩ =
          Classical.choice (bounds C hc).2.2.2.2 ⟨j, hj⟩ := by
      simpa [index, hc, hi, hj] using same
    exact congrArg Subtype.val ((Classical.choice (bounds C hc).2.2.2.2).injective sameIndex)

theorem source_ranges {B : Cell} (A : Source B) :
    ∃ R, Within A.U A.P (carried A.M A.E) A.m (fun z => port z.1 z.2) R :=
  choose_ranges (fun _ hc => source_bounds hc)

theorem child_ranges {B : Cell} {A : Source B} {N : Layout B} (G : Lax610153.Children.Family A N) :
    ∃ T, Within G.U G.ports (fun C => (G.part C).arms) (fun C => (G.part C).m)
      (fun z => port (G.host z.1) z.2) T :=
  choose_ranges (fun _ hc => child_bounds hc)

end Lax610153Proofs
