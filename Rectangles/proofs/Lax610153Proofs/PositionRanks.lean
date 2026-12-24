import Lax610153.Orientation
import Lax610153Proofs.ProjectWalks
namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
variable {k n : ℕ} {P : Lax610153.Walks.System}

/-- When each forward edge advances a bounded row index, a walk
in either orientation has strictly fewer edges than indices. -/
theorem position_ranks (slot : Tick → ℕ → Prop)
    (range : ∀ x j, slot x j → j < k)
    (uniq : ∀ x y i j, slot x i → slot y j → x.1 = y.1 → i = j ∧ x = y)
    (advance : ∀ x y, P x y → ∃ i, slot x i ∧ slot (other y) (i+1))
    {a : ℕ → Tick} (go : follows (fun x y => P x y ∨ P y x) (n+1) a) : n+1 < k := by
  have distinct (x : Tick) : x ≠ other x := by
    intro e
    have ht := congrArg Prod.snd e
    cases h : x.2 <;> simp [other,h] at ht
  have wrong (x : Tick) (i j : ℕ) (hx : slot x i) (hy : slot (other x) j) : False :=
    distinct x (uniq _ _ _ _ hx hy rfl).2
  have bound (l : ℕ) (b : ℕ → Tick)
      (walk : follows (fun x y => P x y ∨ P y x) l b) :
      (∀ i, slot (b 0) i → i + l < k) ∧ (∀ i, slot (other (b 0)) i → l ≤ i) := by
    induction l generalizing b with
    | zero => exact ⟨fun i hi => range _ i hi,fun _ _ => Nat.zero_le _⟩
    | succ l ih =>
      obtain ⟨forward,backward⟩ := ih (fun j => b (j+1)) (fun i hi => walk (i+1) (by omega))
      rcases walk 0 (by omega) with f | rev
      · obtain ⟨i,beg,last⟩ := advance _ _ f
        rw [other_other] at last
        refine ⟨?_,fun j hj => (wrong _ _ _ beg hj).elim⟩
        intro j hj
        have eq := (uniq _ _ _ _ beg hj rfl).1
        have lt := forward _ last
        omega
      · obtain ⟨i,beg,last⟩ := advance _ _ rev
        refine ⟨fun j hj => (wrong _ _ _ hj last).elim,?_⟩
        intro j hj
        have eq := (uniq _ _ _ _ last hj rfl).1
        have le := backward _ beg
        omega
  obtain ⟨forward,backward⟩ := bound _ _ go
  rcases go 0 (by omega) with f | rev
  · obtain ⟨i,beg,_⟩ := advance _ _ f
    have lt := forward _ beg
    omega
  · obtain ⟨i,_,last⟩ := advance _ _ rev
    exact (backward _ last).trans_lt (range _ _ last)

end Lax610153Proofs
