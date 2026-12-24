import Lax610153.Regions
import Mathlib.Data.Finset.SDiff

namespace Lax610153Proofs

open Lax610153.Definitions

/-- Add the neighborhoods already entered and remove the neighborhoods
still to come, retaining the closure of the remaining prefix. -/
def corrected {ι : Type} [DecidableEq ι] (V : Finset ι) (H : ι → Region)
    (B : Region) (T : Finset ι) : Region :=
  (⋃ i ∈ T, H i) ∪ closure (B \ ⋃ i ∈ V \ T, H i)

variable {ι : Type} [DecidableEq ι] {V T T' : Finset ι}
variable {H : ι → Region} {B B' R : Region}

theorem corrected_mono (base : B ⊆ B') (entered : T ⊆ T') :
    corrected V H B T ⊆ corrected V H B' T' := by
  apply Set.union_subset_union
  · intro p hp
    obtain ⟨i, hi, member⟩ := Set.mem_iUnion₂.mp hp
    exact Set.mem_iUnion₂.mpr ⟨i, entered hi, member⟩
  · apply closure_mono
    intro p hp
    refine ⟨base hp.1, ?_⟩
    intro denied
    obtain ⟨i, hi, member⟩ := Set.mem_iUnion₂.mp denied
    obtain ⟨inV, later⟩ := Finset.mem_sdiff.mp hi
    exact hp.2 (Set.mem_iUnion₂.mpr
      ⟨i, Finset.mem_sdiff.mpr ⟨inV, fun now => later (entered now)⟩, member⟩)

theorem entered_subset_corrected {i : ι} (hi : i ∈ T) :
    H i ⊆ corrected V H B T :=
  fun _ hp => Or.inl (Set.mem_iUnion₂.mpr ⟨i, hi, hp⟩)

private theorem entered_misses_later (sub : T ⊆ V)
    (apart : (V : Set ι).PairwiseDisjoint H) {i : ι} (hi : i ∈ T) :
    Disjoint (H i) (⋃ j ∈ V \ T, H j) := by
  apply Set.disjoint_left.mpr
  intro p inI inLater
  obtain ⟨j, hj, inJ⟩ := Set.mem_iUnion₂.mp inLater
  obtain ⟨inV, later⟩ := Finset.mem_sdiff.mp hj
  have ne : i ≠ j := fun eq => later (eq ▸ hi)
  exact Set.disjoint_left.mp (apart (sub hi) inV ne) inI inJ

/-- An unentered box has its entire interior outside the closed
correction, including after taking the closure of the difference. -/
theorem later_interior_disjoint_corrected (sub : T ⊆ V)
    (apart : (V : Set ι).PairwiseDisjoint H) {i : ι} (hi : i ∈ V \ T) :
    Disjoint (interior (H i)) (corrected V H B T) := by
  have exclude : B \ (⋃ j ∈ V \ T, H j) ⊆ (interior (H i))ᶜ := by
    intro p hp inner
    exact hp.2 (Set.mem_iUnion₂.mpr ⟨i, hi, interior_subset inner⟩)
  have avoidClosure := closure_minimal exclude isOpen_interior.isClosed_compl
  apply Set.disjoint_left.mpr
  intro p hp hCorrection
  rcases hCorrection with earlier | after
  · obtain ⟨j, hj, inJ⟩ := Set.mem_iUnion₂.mp earlier
    exact Set.disjoint_left.mp (entered_misses_later sub apart hj) inJ
      (Set.mem_iUnion₂.mpr ⟨i, hi, interior_subset hp⟩)
  · exact avoidClosure after hp

/-- A closed entry region continues to contain its corrected prefix. -/
theorem corrected_subset_entry (closed : IsClosed R) (sub : B ⊆ R)
    (boxes : ∀ i ∈ T, H i ⊆ R) : corrected V H B T ⊆ R := by
  apply Set.union_subset
  · intro p hp
    obtain ⟨i, hi, inBox⟩ := Set.mem_iUnion₂.mp hp
    exact boxes i hi inBox
  · exact closure_minimal (Set.sdiff_subset.trans sub) closed

theorem corrected_closed (boxes : ∀ i ∈ T, IsClosed (H i)) :
    IsClosed (corrected V H B T) :=
  (T.finite_toSet.isClosed_biUnion boxes).union isClosed_closure

/-- Only entered neighborhoods not contained in the prefix are added. -/
noncomputable def added_neighborhoods {ι : Type} (T : Finset ι) (H : ι → Region)
    (B : Region) : Finset ι := by
  classical
  exact T.filter (fun i => ¬ H i ⊆ B)

/-- Only unentered neighborhoods that meet the prefix are removed. -/
noncomputable def removed_neighborhoods {ι : Type} [DecidableEq ι] (V T : Finset ι)
    (H : ι → Region) (B : Region) : Finset ι := by
  classical
  exact (V \ T).filter (fun i => ¬ Disjoint (H i) B)

/-- The correction can be expressed with just the neighborhoods that
need to be changed. An entered neighborhood already in the prefix lies
in its unremoved part, and an unentered neighborhood missing the prefix
cannot remove any point. The identity also holds for a nonclosed input. -/
theorem corrected_changed_neighborhoods (sub : T ⊆ V)
    (apart : (V : Set ι).PairwiseDisjoint H) :
    corrected V H B T =
      (⋃ i ∈ added_neighborhoods T H B, H i) ∪
        closure (B \ ⋃ i ∈ removed_neighborhoods V T H B, H i) := by
  classical
  have difference :
      B \ (⋃ i ∈ V \ T, H i) =
        B \ (⋃ i ∈ removed_neighborhoods V T H B, H i) := by
    ext p
    constructor
    · rintro ⟨within, avoid⟩
      refine ⟨within, fun removed => ?_⟩
      obtain ⟨i, hi, inBox⟩ := Set.mem_iUnion₂.mp removed
      exact avoid (Set.mem_iUnion₂.mpr ⟨i, (Finset.mem_filter.mp hi).1, inBox⟩)
    · rintro ⟨within, avoid⟩
      refine ⟨within, fun later => ?_⟩
      obtain ⟨i, hi, inBox⟩ := Set.mem_iUnion₂.mp later
      have meet : ¬ Disjoint (H i) B := Set.not_disjoint_iff.mpr ⟨p, inBox, within⟩
      exact avoid (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, meet⟩, inBox⟩)
  rw [corrected, difference]
  apply Set.Subset.antisymm
  · intro p hp
    rcases hp with earlier | after
    · obtain ⟨i, hi, inBox⟩ := Set.mem_iUnion₂.mp earlier
      by_cases changeNeeded : ¬ H i ⊆ B
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, changeNeeded⟩, inBox⟩)
      · have within : H i ⊆ B := not_not.mp changeNeeded
        have clear := entered_misses_later sub apart hi
        exact Or.inr (subset_closure (difference ▸
          (show p ∈ B \ ⋃ j ∈ V \ T, H j from
            ⟨within inBox, fun later => Set.disjoint_left.mp clear inBox later⟩)))
    · exact Or.inr after
  · intro p hp
    rcases hp with added | after
    · obtain ⟨i, hi, inBox⟩ := Set.mem_iUnion₂.mp added
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨i, (Finset.mem_filter.mp hi).1, inBox⟩)
    · exact Or.inr after

end Lax610153Proofs
