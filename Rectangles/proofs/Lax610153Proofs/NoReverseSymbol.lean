import Lax610153.Readings
import Lax610153Proofs.ReflectStop
import Lax610153Proofs.PathReverse
import Lax610153Proofs.OldSubwalk

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Traversals Lax610153.Readings Lax610153.ItineraryWindows

theorem journey_run {P : Lax610153.Walks.System} {x y : Tick} {n : ℕ}
    (h : journey P n x y) : ∃ a, follows P n a ∧ a 0 = x ∧ a n = y := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    exact ⟨fun _ => x, fun i hi => (Nat.not_lt_zero i hi).elim, rfl, h⟩
  | succ n ih =>
    obtain ⟨u, edge, remaining⟩ := h
    obtain ⟨a, ha, start, finish⟩ := ih remaining
    let path : ℕ → Tick
      | 0 => x
      | i + 1 => a i
    refine ⟨path, ?_, rfl, finish⟩
    intro i hi
    cases i with
    | zero =>
      change P x (other (a 0))
      rwa [start]
    | succ i =>
      exact ha i (Nat.lt_of_succ_lt_succ hi)

theorem no_reverse_symbol {α : Type} {P E : Lax610153.Walks.System} {k : ℕ}
    {name : Tick → α} {a b : Edge} (p : Paired P) (e : Paired E)
    (sub : ∀ x y, E x y → P x y) (sep : ∀ x y, P x y → ¬sameCopy x y)
    (fine : ∀ x y, (∃ z, P x z ∨ P (other x) z) → (∃ z, P y z ∨ P (other y) z) →
      name x = name y → sameCopy x y)
    (bound : short (old P E) k) (h : jump P E a b) :
    symbol P name k a ≠ (symbol P name k b).swap := by
  obtain ⟨ha, hb, n, run⟩ := h
  obtain ⟨r, followsOld, start, finish⟩ := journey_run run
  have stopAt {x y : Tick} (fresh : E x y) : stop (old P E) x := by
    intro z edge
    have sameTarget := p.matching.1 x z y edge.1 (sub x y fresh)
    exact edge.2 (sameTarget.symm ▸ fresh)
  have pairedOld : Paired (old P E) :=
    ⟨fun x y edge => ⟨p.reverse x y edge.1, fun back => edge.2 (e.reverse y x back)⟩,
      ⟨fun x y z edge next => p.matching.1 x y z edge.1 next.1,
        fun x y z edge next => p.matching.2 x y z edge.1 next.1⟩,
      fun x edge => p.different x edge.1⟩
  have completeOld : complete (old P E) n r := by
    refine ⟨followsOld, ?_, ?_⟩
    · rw [start, other_other]
      exact stopAt (e.reverse _ _ ha)
    · rw [finish]
      exact stopAt hb
  have nk := bound n r followsOld
  have runP : follows P n r := fun i hi => (followsOld i hi).1
  have reverseP : follows P n (flipPath n r) :=
    fun i hi => ((reverse_complete pairedOld completeOld).1 i hi).1
  have reversedStart : flipPath n r 0 = other b.1 := by
    simp only [flipPath, Nat.sub_zero, finish]
  have incident (i : ℕ) (hi : i ≤ n) : ∃ z, P (r i) z ∨ P (other (r i)) z := by
    rcases lt_or_eq_of_le hi with before | eq
    · exact ⟨other (r (i + 1)), Or.inl (runP i before)⟩
    · subst i
      exact ⟨b.2, Or.inl (finish.symm ▸ sub _ _ hb)⟩
  have incidentRev (i : ℕ) : ∃ z, P (flipPath n r i) z ∨ P (other (flipPath n r i)) z := by
    obtain ⟨z, forward | backward⟩ := incident (n - i) (Nat.sub_le n i)
    · exact ⟨z, Or.inr (by simpa only [flipPath, other_other] using forward)⟩
    · exact ⟨z, Or.inl backward⟩
  intro eq
  have sideEq : side P name k a.2 = side P name k b.1 := congrArg Prod.snd eq
  apply word_distinct (fun x y edge => sep x y edge.1) completeOld
  funext i
  have within : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have names := congrFun (congrArg Prod.snd sideEq) ⟨i.val, Nat.lt_succ_of_le (within.trans nk)⟩
  change name (route P (other a.2) i.val) = name (route P (other b.1) i.val) at names
  have plain := route_at p runP i.val within
  have reversed := route_at p reverseP i.val within
  rw [start] at plain
  rw [reversedStart] at reversed
  rw [plain, reversed] at names
  have same := fine _ _ (incident i.val within) (incidentRev i.val) names
  exact Prod.ext same.1 same.2

end Lax610153Proofs
