import Lax610153Proofs.Threshold
import Lax610153Proofs.SpineAxes
import Lax610153Proofs.SpineBounds

/-!
# Free-segment bounds after threshold d

Section 2.1, lines 184–188. Both estimates count contacts of closed
segments in the original plane. The state starts valid by initial_valid.
Theorem finish_threshold produces a valid stopped state from any valid
state. Theorem shorten_and_perturb supplies the geometric argument.
-/

namespace Lax610153Proofs
open Lax610153.Spines Lax610153.Combs Lax610153.Ranking Lax610153.Definitions

variable {ι : Type} {S : ι → Segment} {A : Finset ι} {B : Box ℝ}
  {q q' : State ι} {G : Choice} {g : Rules ι} {d k : ℕ} {l r y : ℝ}

/-- Once a threshold is exhausted, changing finite coordinate exclusions
or the positive overhang tolerance cannot enable another insertion. -/
theorem change_choice (h : Valid S B q) (hd : 0 < d)
    (stop : Saturated S q.free B q.combs G d) (G' : Choice) :
    Saturated S q.free B q.combs G' d := by
  intro l r y hs
  apply crossings_lt_threshold h.input h.closed hd stop
  intro x hx
  exact Set.disjoint_left.mp hs.avoids (show (x, y) ∈ trace l r y from ⟨⟨hx.1.le, hx.2.le⟩, rfl⟩)

variable [DecidableEq ι]

theorem stopped_independent (h : Valid S B q) (hd : 0 < d)
    (stop : Stopped S B g d q) (g' : Rules ι) : Stopped S B g' d q := by
  obtain ⟨hor, ver⟩ := stopped_iff.mp stop
  exact stopped_iff.mpr ⟨change_choice h hd hor _, change_choice (flip_valid h) hd ver _⟩

/-- Combs may touch either endpoint of the test segment. -/
theorem after_threshold (h : Valid S B q) (hd : 0 < d) (stop : Stopped S B g d q)
    (s : Segment) (clear : Disjoint (middle s) q.combs) :
    (contacts S q.free s).card ≤ d + 2 := by
  obtain ⟨hor, ver⟩ := stopped_iff.mp stop
  cases hv : s.vertical with
  | false =>
    rw [horizontal_contacts S q.free hv]
    rw [middle, if_neg (by simp [hv])] at clear
    exact clear_hits_bound h.input h.closed hd hor
      (fun x hx => Set.disjoint_left.mp clear (show (x, s.level) ∈ _ from ⟨hx, rfl⟩))
  | true =>
    rw [vertical_contacts S q.free hv]
    rw [middle, if_pos hv] at clear
    have v := flip_valid h
    exact clear_hits_bound v.input v.closed hd ver
      (fun x hx => Set.disjoint_left.mp clear (show (s.level, x) ∈ _ from ⟨rfl, hx⟩))

/-- The component count refers to the actual planar intersection, including
point components. No prior list of gaps or gap decomposition is needed. -/
theorem after_threshold_components (h : Valid S B q) (hd : 0 < d)
    (stop : Stopped S B g d q) (s : Segment)
    (hk : AtMostComponents (q.combs ∩ points s) k) :
    (contacts S q.free s).card ≤ (k + 1) * (d + 2) := by
  obtain ⟨hor, ver⟩ := stopped_iff.mp stop
  cases hv : s.vertical with
  | false =>
    rw [horizontal_contacts S q.free hv]
    rw [points, if_neg (by simp [hv])] at hk
    exact component_hits_bound h.input h.closed h.away hd hor hk
  | true =>
    rw [vertical_contacts S q.free hv]
    have v := flip_valid h
    exact component_hits_bound v.input v.closed v.away hd ver (vertical_components hv hk)

end Lax610153Proofs
