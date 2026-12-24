import Lax610153.Strips
import Lax610153Proofs.ActualTrace
import Lax610153Proofs.PathReverse
import Lax610153Proofs.StripCount

/-!
# Every finite trace lies in one of the two directions of a strip
-/

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Strips Lax610153.Paths

theorem trace_suffix {P : Lax610153.Walks.System} {a b : ℕ → Tick} {n k i : ℕ}
    (p : Paired P) (c : complete P k b) (go : follows P n a) (le : i ≤ k)
    (eq : a 0 = b i) : i + n ≤ k ∧ ∀ j ≤ n, a j = b (i + j) := by
  have tail {m : ℕ} (within : i + m ≤ k) : follows P m (fun j => b (i + j)) := by
    intro r hr
    have edge := c.1 (i + r) (by omega)
    simpa only [Nat.add_assoc] using edge
  have start : a 0 = (fun j => b (i + j)) 0 := by
    simpa only [Nat.add_zero] using eq
  have within : i + n ≤ k := by
    apply le_of_not_gt
    intro past
    let r := k - i
    have last : i + r = k := by omega
    have rn : r < n := by omega
    have initial : follows P r a := fun j hj => go j (hj.trans rn)
    have same := actual_trace p.matching initial (tail last.le) start r le_rfl
    change a r = b (i + r) at same
    rw [last] at same
    have edge := go r rn
    rw [same] at edge
    exact c.2.2 _ edge
  exact ⟨within, actual_trace p.matching go (tail within) start⟩

theorem strip_exhaustion {U : Set Strip} {D : Set Tick} {P : Lax610153.Walks.System}
    (p : Paired P) (til : Lax610153.Strips.Tiling D P U)
    (flip : ∀ x ∈ D, other x ∈ D) {a : ℕ → Tick} {n : ℕ}
    (hx : a 0 ∈ D) (go : follows P n a) :
    ∃ u ∈ U, ∃ x ∈ u.start, ∃ i, i + n ≤ u.len ∧
      ((∀ j ≤ n, a j = u.route x (i + j)) ∨
        (∀ j ≤ n, a j = flipPath u.len (u.route x) (i + j))) := by
  obtain ⟨⟨u, j⟩, ⟨⟨hu, hj⟩, front | back⟩, _⟩ := locate_unique til flip (a 0) hx
  · obtain ⟨x, hx, eq⟩ := front
    obtain ⟨within, states⟩ := trace_suffix p ((til.valid u hu).trace x hx) go hj eq.symm
    exact ⟨u, hu, x, hx, j, within, Or.inl states⟩
  · obtain ⟨x, hx, eq⟩ := back
    change j ≤ u.len at hj
    change u.route x j = other (a 0) at eq
    let i := u.len - j
    have start : a 0 = flipPath u.len (u.route x) i := by
      have flipIndex : u.len - i = j := by omega
      rw [flipPath, flipIndex, eq, other_other]
    obtain ⟨within, states⟩ := trace_suffix p (reverse_complete p ((til.valid u hu).trace x hx))
      go (Nat.sub_le ..) start
    exact ⟨u, hu, x, hx, i, within, Or.inr states⟩

end Lax610153Proofs
