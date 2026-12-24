import Lax610153Proofs.ActualTrace
import Lax610153Proofs.ProjectWalks

open scoped Classical

namespace Lax610153Proofs
open Lax610153.Availability Lax610153.Walks Lax610153.Orientation Lax610153.TimeRanges

private theorem append_journey {P : Lax610153.Walks.System} {n : ℕ} {x y z : Tick}
    (run : journey P n x y) (edge : P y (other z)) : journey P (n + 1) x z := by
  induction n generalizing x with
  | zero =>
    change x = y at run
    subst x
    exact ⟨z, edge, rfl⟩
  | succ n ih =>
    obtain ⟨u, xu, rest⟩ := run
    exact ⟨u, xu, ih rest⟩

private theorem reverse_journey_of_symmetric {P : Lax610153.Walks.System} {n : ℕ} {x y : Tick}
    (symm : ∀ x y, P x y → P y x) (run : journey P n x y) :
    journey P n (other y) (other x) := by
  induction n generalizing x with
  | zero =>
    change x = y at run
    exact congrArg other run.symm
  | succ n ih =>
    obtain ⟨u, xu, rest⟩ := run
    apply append_journey (ih rest)
    rw [other_other]
    exact symm _ _ xu

theorem journey_reverse {P : Lax610153.Walks.System} {n : ℕ} {x y : Tick}
    (p : Paired P) (j : journey P n x y) : journey P n (other y) (other x) :=
  reverse_journey_of_symmetric p.reverse j

variable {m b : ℕ} {F E : Lax610153.Walks.System} {U V : Systems m}
variable {X : ListOfWalks m} {score : Scores m} {w : Tick → Fin m} {v : Fin m}
variable {n : ℕ} {a : ℕ → Tick}

theorem projected_tests (proj : Projects F) (pair : Paired (U v))
    (len : Lengths F U X score w) (all : ∀ k x y, 0 < k → journey (U v) k x y → X v x k)
    (sub : ∀ x y, V v x y → moved F (U v) x y ∨ E x y ∨ E y x)
    (go : follows (V v) n a) (few : ((Finset.range n).filter (newAt E a)).card < b) :
    tests b E score v a n := by
  have movedSymm : ∀ x y, moved F (U v) x y → moved F (U v) y x := by
    rintro x y ⟨u, z, xu, yz, uz⟩
    exact ⟨z, u, yz, xu, pair.reverse u z uz⟩
  have project {k : ℕ} {x y : Tick} (pos : 0 < k) (path : journey (moved F (U v)) k x y) :
      ∃ u, F u x ∧ X v u k := by
    cases k with
    | zero => exact (Nat.not_lt_zero _ pos).elim
    | succ k =>
      obtain ⟨⟨u, z⟩, ⟨transfer, _, run⟩, _⟩ := proj.walks (U v) k x y path
      exact ⟨u, transfer, all (k + 1) u z pos run⟩
  refine ⟨few, ?_⟩
  intro l r lr rn oldOnly
  have segment (s t : ℕ) (ls : l ≤ s) (st : s ≤ t) (tr : t ≤ r) :
      journey (moved F (U v)) (t - s) (a s) (a t) := by
    have trace : follows (moved F (U v)) (t - s) (fun i => a (s + i)) := by
      intro i hi
      have edge := go (s + i) (by omega)
      have allowed := (sub _ _ edge).resolve_right (oldOnly (s + i) (by omega) (by omega))
      simpa only [Nat.add_assoc] using allowed
    have endIndex : s + (t - s) = t := by omega
    simpa only [Nat.add_zero, endIndex] using follows_journey trace
  constructor
  · apply (len.exact v (a l) (r - l)).mpr
    intro k pos longer
    have path : journey (moved F (U v)) k (a l) (a (l + k)) := by
      have length : l + k - l = k := by omega
      simpa only [length] using segment l (l + k) le_rfl (by omega) (by omega)
    exact ⟨⟨_, path⟩, project pos path⟩
  · apply (len.exact v (other (a r)) (r - l)).mpr
    intro k pos longer
    have length : r - (r - k) = k := by omega
    have forward := segment (r - k) r (by omega) (by omega) le_rfl
    have path : journey (moved F (U v)) k (other (a r)) (other (a (r - k))) := by
      simpa only [length] using reverse_journey_of_symmetric movedSymm forward
    exact ⟨⟨_, path⟩, project pos path⟩

end Lax610153Proofs
