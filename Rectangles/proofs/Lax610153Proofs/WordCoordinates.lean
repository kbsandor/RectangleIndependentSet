import Lax610153.Readings

namespace Lax610153Proofs
open Lax610153.Words Lax610153.Readings

/-- The finite coordinates of the radius-`3*s` word cover exactly its
symmetric integer offsets. -/
theorem word_coordinates {α : Type} (s : ℕ) (σ : ℤ → α) (i j : ℤ) :
    (fun d : Fin (6 * s + 1) => some (σ (i + (d.val : ℤ) - 3 * (s : ℤ)))) =
      (fun d : Fin (6 * s + 1) => some (σ (j + (d.val : ℤ) - 3 * (s : ℤ)))) ↔
      SameWord σ (3 * (s : ℤ)) i j := by
  constructor
  · intro same d hd
    have low := hd.1
    have high := hd.2
    let k : Fin (6 * s + 1) := ⟨(d + 3 * (s : ℤ)).toNat, by omega⟩
    have offset : (k.val : ℤ) = d + 3 * (s : ℤ) := by
      dsimp [k]
      omega
    have left : i + (k.val : ℤ) - 3 * (s : ℤ) = i + d := by omega
    have right : j + (k.val : ℤ) - 3 * (s : ℤ) = j + d := by omega
    exact Option.some.inj (by simpa only [left, right] using congrFun same k)
  · intro same
    funext d
    have size := d.isLt
    have hd : (d.val : ℤ) - 3 * (s : ℤ) ∈ Set.Icc (-(3 * (s : ℤ))) (3 * (s : ℤ)) :=
      ⟨by omega, by omega⟩
    have word := same _ hd
    exact congrArg some (by simpa only [sub_eq_add_neg, add_assoc] using word)

/-- Pairwise distinct words on the integer window remain distinct when
written in the finite coordinate representation. -/
theorem word_window {α : Type} {s : ℕ} {σ : ℤ → α} {a : ℤ}
    (dis : ∀ x ∈ Set.Icc a (a + (s : ℤ)), ∀ y ∈ Set.Icc a (a + (s : ℤ)),
      x < y → ¬ SameWord σ (3 * (s : ℤ)) x y) :
    Function.Injective (fun i : Fin (s + 1) => fun d : Fin (6 * s + 1) =>
      some (σ (a + (i.val : ℤ) + (d.val : ℤ) - 3 * (s : ℤ)))) := by
  intro i j eq
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have xi : a + (i.val : ℤ) ∈ Set.Icc a (a + (s : ℤ)) := ⟨by omega, by omega⟩
  have xj : a + (j.val : ℤ) ∈ Set.Icc a (a + (s : ℤ)) := ⟨by omega, by omega⟩
  have same := (word_coordinates s σ (a + (i.val : ℤ)) (a + (j.val : ℤ))).mp eq
  rcases lt_trichotomy (a + (i.val : ℤ)) (a + (j.val : ℤ)) with low | equal | high
  · exact (dis _ xi _ xj low same).elim
  · omega
  · exact (dis _ xj _ xi high (fun d hd => (same d hd).symm)).elim

end Lax610153Proofs
