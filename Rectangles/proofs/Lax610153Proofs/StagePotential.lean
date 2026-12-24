import Lax610153.Overlay
import Lax610153Proofs.CornerRecurrence
import Lax610153Proofs.ScaleRecurrence
import Lax610153Proofs.ExplicitFactor

namespace Lax610153Proofs

open Lax610153.Groups Lax610153.Spines Lax610153.Levels
open Lax610153.Versions (base)
open Lax610153.Overlay Lax610153.StripSchedule Lax610153.RowAccounting

variable {ι : Type} [DecidableEq ι] {S : ι → Segment} {B : Cell} {m s : ℕ}
variable {k l : Level S B m s} {X Y : Sheet m s} {v : Fin m} {D : Stage ι s}
variable {H : Memory} {F : Finset Segment} {d d' L : ℕ}

private theorem stage_coefficient {m s : ℕ} (hm : 4 ≤ m) (hs : 4 ≤ s) :
    1 + m ≤ (m * s * (base s)^m)^32 := by
  have sPos : 0 < s := by omega
  have bPos : 0 < base s := Nat.mul_pos (by decide) (pow_pos sPos _)
  have kPos : 1 ≤ (base s)^m := pow_pos bPos _
  have ms : 4 * m ≤ m * s := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left m hs
  have lo : 1 + m ≤ m * s * (base s)^m :=
    (show 1 + m ≤ m * s by omega).trans
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (m * s) kPos)
  exact lo.trans (by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (show 1 ≤ m * s * (base s)^m by omega) (show 1 ≤ 32 by decide))

/-- The stages supply the three inputs to the scale recurrence with the
same coefficient, including a possible repeat of the empty level. -/
theorem stage_count_bounds (hm : 4 ≤ m) (hs : 4 ≤ s)
    (here : AtScale F v (L^2) d H k l X Y D) (follow : followsLevel k l d' X Y) :
    let c := (m*s*(base s)^m)^32
    Q l.book Y ≤ c * (Q k.book X + l.A.M.ncard) ∧
      L^2 * selected D ≤ (interiorCorners B H.earlier).ncard + c * Q l.book Y ∧
      (interiorCorners B D.next.earlier).ncard ≤ (interiorCorners B H.earlier).ncard +
        c * (Q k.book X + selected D) := by
  intro c
  obtain ⟨slabs, _⟩ := corner_recurrence_coefficients m s hm hs
  have hc : 1 + m ≤ c := stage_coefficient hm hs
  refine ⟨?_, ?_, ?_⟩
  · rcases follow with ⟨rfl, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, bound⟩
    · exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact bound.trans (Nat.mul_le_mul_right _ (explicit_factor m s hm hs))
  · refine here.markCount.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    omega
  · exact here.cornerCount.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ slabs) _)

/-- One actual stage incurs the scale potential charged by the row and corner counts. -/
theorem stage_potential_step (hm : 4 ≤ m) (hs : 4 ≤ s) (hL : 1 ≤ L)
    (here : AtScale F v (L^2) d H k l X Y D) (follow : followsLevel k l d' X Y) :
    let c := (m*s*(base s)^m)^32
    Q l.book Y + (interiorCorners B D.next.earlier).ncard + L * selected D ≤
      c^4 * (Q k.book X + (interiorCorners B H.earlier).ncard + l.A.M.ncard) := by
  intro c
  have hc : 1 + m ≤ c := stage_coefficient hm hs
  obtain ⟨rows, marks, corners⟩ := stage_count_bounds hm hs here follow
  exact scale_potential_step (by omega) hL rows marks corners

/-- At the first occupied stage the empty memory and known initial row
count remove the predecessor charge from the potential bound. -/
theorem stage_potential_initial (hm : 4 ≤ m) (hs : 4 ≤ s) (hL : 2 ≤ L)
    (here : AtScale F v (L^2) d H k l X Y D) (follow : followsLevel k l d' X Y)
    (empty : H = emptyMemory) (init : Q k.book X = 1 + m) (spine : 1 ≤ l.A.M.ncard) :
    let c := (m*s*(base s)^m)^32
    Q l.book Y + (interiorCorners B D.next.earlier).ncard + L * selected D ≤
      c^4 * l.A.M.ncard := by
  intro c
  have hc : 1 + m ≤ c := stage_coefficient hm hs
  obtain ⟨rows, marks, corners⟩ := stage_count_bounds hm hs here follow
  have emptyCorners : (interiorCorners B H.earlier).ncard = 0 := by
    simp [empty, emptyMemory, interiorCorners]
  rw [init] at rows corners
  simp only [emptyCorners, Nat.zero_add] at marks corners
  exact scale_potential_initial (by omega) hL hc spine rows marks corners

end Lax610153Proofs
