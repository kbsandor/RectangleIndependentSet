import Lax610153Proofs.RequiredUpdate

namespace Lax610153Proofs
open Lax610153.Predecessor Lax610153.Spines Lax610153.Extensions Lax610153.Combs
open Lax610153.Groups Lax610153.Required

/-- New undiscarded teeth are bounded in number by the input segments
consumed between the two stages. -/
theorem assigned_count {B : Cell} {A T : Source B} {ι : Type} [DecidableEq ι]
    {S : ι → Segment} {q r : State ι} (keep : A.D ⊆ T.D)
    (teeth : Rod.bar '' (T.D \ T.M) =
      Rod.bar '' (A.D \ A.M) ∪ S '' ((q.free : Set ι) \ (r.free : Set ι))) :
    let W := {j ∈ T.D \ T.M | j ∉ A.D ∧ j ∉ discarded T}
    W.Finite ∧ W.ncard ≤ (q.free \ r.free).card := by
  intro W
  have sub : W ⊆ T.D := fun _ hw => hw.1.1
  have finite := T.plan.diagram.finite.subset sub
  have inj : Set.InjOn Rod.bar T.D := by
    intro i hi j hj eq
    by_contra ne
    exact no_parallel (T.plan.diagram.generic i hi j hj ne)
      (congrArg Segment.vertical eq) 0 0 (congrArg (fun s : Segment => along s 0) eq)
  let used := q.free \ r.free
  have usedSet : (used : Set ι) = (q.free : Set ι) \ (r.free : Set ι) := Finset.coe_sdiff _ _
  have fromUsed : Rod.bar '' W ⊆ S '' (used : Set ι) := by
    rintro _ ⟨i, hi, rfl⟩
    have source : i.bar ∈ Rod.bar '' (T.D \ T.M) := Set.mem_image_of_mem _ hi.1
    rw [teeth, ← usedSet] at source
    rcases source with ⟨j, hj, eq⟩ | fresh
    · have same := inj (keep hj.1) hi.1.1 eq
      exact (hi.2.1 (same ▸ hj.1)).elim
    · exact fresh
  refine ⟨finite, ?_⟩
  calc
    W.ncard = (Rod.bar '' W).ncard := (inj.mono sub).ncard_image.symm
    _ ≤ (S '' (used : Set ι)).ncard := Set.ncard_le_ncard fromUsed (used.finite_toSet.image S)
    _ ≤ (used : Set ι).ncard := Set.ncard_image_le used.finite_toSet
    _ = (q.free \ r.free).card := Set.ncard_coe_finset used

end Lax610153Proofs
