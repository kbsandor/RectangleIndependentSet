import Lax610153.Faster
import Lax610153Proofs.FastTimeCap

namespace Lax610153Proofs
open Lax610153.Ranking Lax610153.BinaryTime Lax610153.Faster
open Lax610153.FastLift Lax610153.CappedWidth

set_option exponentiation.threshold 9000 in
theorem faster_boundary (n k e : ℕ) :
    boundary n k e = min (n+1) ((gap k)^e) := by
  unfold boundary gap
  simp only [capped_pow_eq,cap_mul_operands,clamp_mul_left]
  rw [Nat.mul_comm ((Lax610153.Versions.base (s k)) ^ m k),
    cap_power_base, fast_scale_target]
  change min (n+1) ((2 ^ Nat.clog 2 (min (n+1) ((Z k)^8712)))^e) = _
  rw [← cap_power_base (n+1) (2 ^ Nat.clog 2 (min (n+1) ((Z k)^8712))),
    cap_round_target,cap_power_base]

theorem faster_rectangles_eq {n : ℕ} (ε : ℚ) (a : Bool) (B : Fin n → Box ℚ)
    (w : Fin n → ℚ) :
    rectangles ε a B w = Lax610153.FastTime.select (Lax610153.FastLift.width (accuracy ε)) a B w := by
  unfold rectangles
  rw [faster_boundary]
  let W := Lax610153.FastLift.width (accuracy ε)
  change Lax610153.FastTime.select (min (n+1) W) a B w = Lax610153.FastTime.select W a B w
  by_cases h : n < W
  · simp only [Lax610153.FastTime.select,if_pos h,if_pos (show n < min (n+1) W by omega)]
  · rw [min_eq_right (by omega : W ≤ n+1)]

theorem faster_segments_eq {n : ℕ} (ε : ℚ) (a : Bool) (S : Fin n → Lax610153.OriginalSegments.Segment)
    (w : Fin n → ℚ) :
    segments ε a S w = Lax610153.RefinedTable.select (budget (accuracy ε)) a S w := by
  unfold segments
  rw [faster_boundary]
  let W := budget (accuracy ε)
  change Lax610153.RefinedTable.select (min (n+1) W) a S w = Lax610153.RefinedTable.select W a S w
  by_cases h : n < W
  · simp only [Lax610153.RefinedTable.select,if_pos h,if_pos (show n < min (n+1) W by omega)]
  · rw [min_eq_right (by omega : W ≤ n+1)]

end Lax610153Proofs
