import Lax610153.WindowTests
import Lax610153Proofs.OffsetTrace
import Lax610153Proofs.WordCoordinates

namespace Lax610153Proofs
open Lax610153.WindowTests Lax610153.Readings Lax610153.Traversals Lax610153.Copies
open Lax610153.Words Lax610153.Deletions

/-- A retained traversal on the central part of an actual sufficiently
long chain cannot be marked by the corresponding integer word test. -/
theorem real_marker {α : Type} [Fintype α] {m s : ℕ}
    {R : Fin m → Edge → Edge → Prop} {name : Fin m → Edge → α}
    {v : Fin m} {a : ℤ → Edge} {i : ℤ} {ret : Fin m → Edge → Option ℤ}
    {c : Lax610153.Deletions.Choice m s (Alphabet s α)}
    (p : PartialMatching (R v)) (run : chain (R v) a (-(14 * (s : ℤ))) (14 * s))
    (mid : i ∈ Set.Icc (-(9 * (s : ℤ))) (9 * s)) (clear : safe R name ret c v (a i)) :
    ¬ Marked (fun j => name v (a j)) s (score s (fun j => name v (a j)) (c.priority v)) i := by
  intro markedAt
  obtain ⟨l, endpoint, distinct, minimum⟩ := markedAt
  let σ (j : ℤ) := name v (a j)
  have endFlag : ∃ late : Bool, l = i + windowStart s late ∧
      l + ((if late then Fin.last s else 0 : Fin (s + 1)).val : ℤ) = i := by
    rcases endpoint with eq | eq
    · exact ⟨false, by simp [windowStart, eq], by simp [eq]⟩
    · exact ⟨true, by simp [windowStart, eq], by simp [eq]⟩
  obtain ⟨late, start, last⟩ := endFlag
  have low : i - (s : ℤ) ≤ l := by
    cases late <;> simp [windowStart] at start <;> omega
  have high : l ≤ i := by
    cases late <;> simp [windowStart] at start <;> omega
  have midLo := mid.1
  have midHi := mid.2
  have base : i ∈ Set.Icc (-(14 * (s : ℤ))) (14 * s) := ⟨by omega, by omega⟩
  have entire : full s (R v) (a i) (windowStart s late) := by
    intro d hd
    have dlo := hd.1
    have dhi := hd.2
    have place : i + d ∈ Set.Icc (-(14 * (s : ℤ))) (14 * s) := ⟨by omega, by omega⟩
    exact ⟨a (i + d), offset_chain p run base place⟩
  have reading (k : Fin (s + 1)) :
      readWord s (R v) (name v) (a i) (windowStart s late + (k.val : ℤ)) =
        fun d : Fin (6 * s + 1) => some (σ (l + (k.val : ℤ) + (d.val : ℤ) - 3 * s)) := by
    funext d
    have hk := k.isLt
    have hd := d.isLt
    let shift := windowStart s late + (k.val : ℤ) + (d.val : ℤ) - 3 * s
    have index : i + shift = l + (k.val : ℤ) + (d.val : ℤ) - 3 * s := by
      dsimp [shift]
      omega
    have place : i + shift ∈ Set.Icc (-(14 * (s : ℤ))) (14 * s) := by
      rw [index]
      exact ⟨by omega, by omega⟩
    change (offset (R v) (a i) shift).map (name v) = _
    rw [offset_chain p run base place, Option.map_some, index]
  have detect (e : Edge) (forward : Bool) (same : oriented e forward = a i) :
      marked (checked s R name ret) c v e.1 e.2 := by
    let d := (forward, late)
    have word (k : Fin (s + 1)) :
        (checked s R name ret).word v e.1 e.2 d k =
          number s α (fun j : Fin (6 * s + 1) => some (σ (l + (k.val : ℤ) + (j.val : ℤ) - 3 * s))) := by
      change number s α (readWord s (R v) (name v) (oriented e forward)
        (windowStart s late + (k.val : ℤ))) = _
      rw [same, reading k]
    refine ⟨d, ⟨?_, ?_⟩, ?_⟩
    · change full s (R v) (oriented e forward) (windowStart s late)
      rwa [same]
    · intro k k' eq
      rw [word k, word k'] at eq
      exact (word_window distinct) ((number s α).injective eq)
    · intro k
      have hk := k.isLt
      have hk' : l + (k.val : ℤ) ∈ Set.Icc l (l + (s : ℤ)) := ⟨by omega, by omega⟩
      have best := minimum _ hk'
      let endIndex : Fin (s + 1) := if late then Fin.last s else 0
      change c.priority v ((checked s R name ret).word v e.1 e.2 d endIndex) ≤
        c.priority v ((checked s R name ret).word v e.1 e.2 d k)
      rw [word endIndex, word k]
      change score s σ (c.priority v) i ≤ score s σ (c.priority v) (l + (k.val : ℤ)) at best
      have endEq : l + (endIndex.val : ℤ) = i := last
      rw [← endEq] at best
      unfold score at best
      exact_mod_cast best
  rcases clear with good | good
  · exact good (detect (a i) false (by simp [oriented]))
  · exact good (detect (rev (a i)) true (by simp [oriented, rev]))

end Lax610153Proofs
