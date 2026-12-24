import Lax610153.Availability
import Lax610153Proofs.ProjectWalks

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Availability

/-- Each updated edge is admitted as a walk of length one. -/
theorem admit_one {m b : ℕ} {U U' : Systems m} {F E : Lax610153.Walks.System}
    {X : ListOfWalks m} {p : Scores m} {winner : Tick → Fin m}
    (hb : 1 < b) (old : ∀ v x y, U v x y → X v x 1) (pairs : ∀ v, Paired (U v))
    (h : Lengths F U X p winner)
    (sub : ∀ v x y, U' v x y → moved F (U v) x y ∨ E x y ∨ E y x) :
    ∀ v x y, U' v x y → admitted b E p U' v x 1 := by
  classical
  intro v x y edge
  let a (i : ℕ) : Tick := if i = 0 then x else other y
  have start : a 0 = x := by simp [a]
  have arrive : other (a 1) = y := by simp [a, other_other]
  have score {s t : Tick} (step : moved F (U v) s t) : 1 ≤ p v s := by
    apply (h.exact v s 1).mpr
    intro k kp kle
    have hk : k = 1 := by omega
    subst k
    have path : journey (moved F (U v)) 1 s (other t) :=
      ⟨other t, by rwa [other_other], rfl⟩
    obtain ⟨u, w, hu, _, prev⟩ := step
    exact ⟨⟨other t, path⟩, ⟨u, hu, old v u w prev⟩⟩
  refine ⟨a, start, ?_, ?_, ?_⟩
  · intro i hi
    have zero : i = 0 := by omega
    subst i
    simpa only [start, arrive] using edge
  · have card : ((Finset.range 1).filter (newAt E a)).card ≤ 1 := by
      simpa only [Finset.card_range] using Finset.card_filter_le (Finset.range 1) (newAt E a)
    exact card.trans_lt hb
  · intro l r lr rn clear
    by_cases eq : l = r
    · rw [eq, Nat.sub_self]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · have lzero : l = 0 := by omega
      have rone : r = 1 := by omega
      subst l
      subst r
      have noNew := clear 0 le_rfl (by decide)
      change ¬ (E (a 0) (other (a 1)) ∨ E (other (a 1)) (a 0)) at noNew
      rw [start, arrive] at noNew
      have forward := (sub v x y edge).resolve_right noNew
      have backward : moved F (U v) y x := by
        obtain ⟨u, w, hu, hw, prev⟩ := forward
        exact ⟨w, u, hw, hu, (pairs v).reverse u w prev⟩
      simpa only [Nat.sub_zero, start, arrive] using And.intro (score forward) (score backward)

end Lax610153Proofs
