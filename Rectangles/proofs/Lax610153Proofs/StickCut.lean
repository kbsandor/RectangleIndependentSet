import Lax610153.Sweeps
import Lax610153Proofs.Clamp

namespace Lax610153Proofs
open Lax610153.Sweeps Lax610153.Shapes Lax610153.Definitions Lax610153.Patterns

private theorem clipped_faces {b B l r x h u y z : ℝ} (base : x ∈ Set.Ioo b B)
    (tip : h < r) (hu : u ∈ Set.Ioc 0 h) (clear : x ≤ y → h < z) :
    ((x = clip b B y ∧ u ∈ Set.Icc 0 (clip l r z)) ∨
      (u = clip l r z ∧ x ∈ Set.Icc 0 (clip b B y))) ↔ y = x := by
  have same : clip b B y = x ↔ y = x := (clamp_cross base).2.2
  have beyond (hy : x ≤ y) : u < clip l r z :=
    hu.2.trans_lt ((clamp_arm_condition (l := l) (r := r) (tip := h) (x := z) (y := y) base).2.mpr
      (Or.inr ⟨clear hy, tip⟩))
  constructor
  · rintro (⟨heq, _⟩ | ⟨heq, bound⟩)
    · exact same.mp heq.symm
    · have hy : x ≤ y := le_of_not_gt fun hy =>
        ((clamp_cross base).1.mpr hy).not_ge bound.2
      exact ((beyond hy).ne heq).elim
  · intro heq
    exact Or.inl ⟨(same.mpr heq).symm, ⟨hu.1.le, (beyond heq.ge).le⟩⟩

/-- The moving cut meets a supported arm exactly at its event, when it
contains the entire arm. -/
theorem stick_cut {l r : Point} {v : Bool} {x h : ℝ} (f : ℝ ≃o ℝ)
    (base : x ∈ Set.Ioo (coord l v) (coord r v)) (tip : h < coord r (!v))
    (inner : stick v x h ⊆ interior (band l r)) (passed : passes f v x h) (t : ℝ) :
    (if t = event f v x then stick v x h else ∅) =
      stick v x h ∩ cut l r (window l r f t) := by
  have faces (u : ℝ) (hu : u ∈ Set.Ioc 0 h) :
      pair v x u ∈ (face (window l r f t) true ∪ face (window l r f t) false) ↔
        t = event f v x := by
    cases v
    · change ((u = clip l.1 r.1 t ∧ x ∈ Set.Icc 0 (clip l.2 r.2 (f t))) ∨
        (x = clip l.2 r.2 (f t) ∧ u ∈ Set.Icc 0 (clip l.1 r.1 t))) ↔ t = f.symm x
      rw [or_comm, f.eq_symm_apply]
      exact clipped_faces base tip hu (fun le => f.lt_iff_lt.mp (passed.trans_le le))
    · change ((x = clip l.1 r.1 t ∧ u ∈ Set.Icc 0 (clip l.2 r.2 (f t))) ∨
        (u = clip l.2 r.2 (f t) ∧ x ∈ Set.Icc 0 (clip l.1 r.1 t))) ↔ t = x
      exact clipped_faces base tip hu (fun le => passed.trans_le (f.monotone le))
  ext z
  by_cases heq : t = event f v x
  · rw [if_pos heq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have mem : pair v x u ∈ stick v x h := Set.mem_image_of_mem _ hu
      exact ⟨mem, inner mem, (faces u hu).mpr heq⟩
    · exact fun hz => hz.1
  · rw [if_neg heq]
    constructor
    · exact fun hz => hz.elim
    · rintro ⟨⟨u, hu, rfl⟩, _, faceMem⟩
      exact (heq ((faces u hu).mp faceMem)).elim

end Lax610153Proofs
