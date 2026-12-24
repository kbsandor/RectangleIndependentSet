import Lax610153Proofs.CombInvariant

namespace Lax610153Proofs
open Lax610153.Spines Lax610153.Combs Lax610153.Ranking Lax610153.Definitions

variable {ι : Type} {S : ι → Segment} {A : Finset ι} {B : Box ℝ}
  {q q' : State ι} {G : Choice} {g : Rules ι} {d k : ℕ} {l r y : ℝ}

variable [DecidableEq ι]

theorem draw_decreases (h : Draw S B G d q q') : q'.free.card + d ≤ q.free.card := by
  obtain ⟨l, r, y, _, hd, rfl⟩ := h
  have sub : crossings S q.free l r y ⊆ q.free :=
    fun _ hi => (mem_crossings.mp hi).1
  exact (Nat.add_le_add_left hd _).trans (Finset.card_sdiff_add_card_eq_card sub).le

theorem step_decreases (h : Step S B g d q q') : q'.free.card + d ≤ q.free.card := by
  rcases h with h | h
  · exact draw_decreases h
  · exact draw_decreases (q := flipState q) (q' := flipState q') h

theorem reached_valid (h : Valid S B q) (path : Relation.ReflTransGen (Step S B g d) q q') :
    Valid S B q' := by
  induction path with
  | refl => exact h
  | tail _ step ih => exact step_valid ih step

/-- The argument is by the number of remaining free segments. No choice
of implementation or real-number decision procedure is required. -/
theorem finish_threshold (g : Rules ι) (hd : 0 < d) {q : State ι} (h : Valid S B q) :
    ∃ q', Relation.ReflTransGen (Step S B g d) q q' ∧ Valid S B q' ∧ Stopped S B g d q' := by
  by_cases stop : Stopped S B g d q
  · exact ⟨q, .refl, h, stop⟩
  · unfold Stopped at stop
    push Not at stop
    obtain ⟨r, step⟩ := stop
    obtain ⟨t, path, ht, halt⟩ := finish_threshold g hd (q := r) (step_valid h step)
    exact ⟨t, path.head step, ht, halt⟩
termination_by q.free.card
decreasing_by
  have := step_decreases step
  omega

theorem stopped_iff :
    Stopped S B g d q ↔
    Saturated S q.free B q.combs (g q false) d ∧
    Saturated (turn ∘ S) q.free (flipBox B) (flipState q).combs (g q true) d := by
  constructor
  · intro stop
    constructor
    · intro l r y hs
      exact lt_of_not_ge fun hd =>
        stop (insertComb S q l r y) (Or.inl ⟨l, r, y, hs, hd, rfl⟩)
    · intro l r y hs
      exact lt_of_not_ge fun hd =>
        stop (flipState (insertComb (turn ∘ S) (flipState q) l r y))
          (Or.inr ⟨l, r, y, hs, hd, flip_twice _⟩)
  · rintro ⟨h, v⟩ _ (⟨l, r, y, hs, hd, _⟩ | ⟨l, r, y, hs, hd, _⟩)
    · exact (h l r y hs).not_ge hd
    · exact (v l r y hs).not_ge hd

end Lax610153Proofs
