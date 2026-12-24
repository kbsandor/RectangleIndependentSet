import Lax610153.Extensions
import Lax610153.Rotate
import Lax610153Proofs.CombInvariant

namespace Lax610153Proofs
open Lax610153.Extensions Lax610153.Spines Lax610153.Combs Lax610153.Definitions
open Lax610153.Ranking Lax610153.Rotate

theorem flipRod_twice (i : Rod) : flipRod (flipRod i) = i := by
  cases i
  simp [flipRod, turn_twice]

private theorem separate_turns {s t : Segment} (h : Separate s t) :
    Separate (turn s) (turn t) := by
  simpa only [Separate, turn_twice, and_comm] using h

theorem recorded_flip {ι : Type} {S : ι → Segment} {B : Box ℝ} {q : State ι}
    {D : Set Rod} (h : Recorded S B q D) :
    Recorded (turn ∘ S) (flipBox B) (flipState q) (flipRod '' D) := by
  refine ⟨flip_valid h.valid, ⟨h.diagram.finite.image _, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ p hp
    have hp' := h.diagram.inside i hi ((turn_points i.bar p).mp hp)
    exact ⟨hp'.2, hp'.1⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
    exact separate_turns (h.diagram.generic i hi j hj (fun hEq => hne (congrArg flipRod hEq)))
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro p hpi hpj
    exact Set.disjoint_left.mp (h.diagram.apart i hi j hj hne)
      ((turn_points i.bar p).mp hpi) ((turn_points j.bar p).mp hpj)
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ heq hne
    refine h.diagram.base i hi j hj heq ?_
    intro heqVertical
    apply hne
    exact congrArg Bool.not heqVertical
  · ext p
    change p ∈ drawing (flipRod '' D) ↔ p.swap ∈ q.combs
    rw [← h.exactUnion]
    unfold drawing
    constructor
    · intro hp
      obtain ⟨_, ⟨i, hi, rfl⟩, hpi⟩ := Set.mem_iUnion₂.mp hp
      exact Set.mem_iUnion₂.mpr ⟨i, hi, (turn_points i.bar p).mp hpi⟩
    · intro hp
      obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.mp hp
      exact Set.mem_iUnion₂.mpr ⟨flipRod i, ⟨i, hi, rfl⟩, (turn_points i.bar p).mpr hpi⟩
  · rintro _ ⟨i, hi, rfl⟩ t ht
    exact separate_turns (h.reserved i hi t ht)

end Lax610153Proofs
