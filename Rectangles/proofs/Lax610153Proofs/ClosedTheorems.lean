import Lax610153Proofs.DecoderSpec
import Lax610153Proofs.Faster
import Lax610153Proofs.FastIsolation
import Lax610153Proofs.FastTimeAccuracy

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.BitStacks Lax610153.Computing
open Lax610153.Ranking Lax610153.Definitions Lax610153.BinaryTime Lax610153.BitDecoder
open Lax263307.WeightedIndependentSet

/-- One deterministic binary program for both contact conventions.
Under the closed convention its original input may contain segments and points. -/
theorem faster_rectangle_time_of_valid :
    ∃ (p : Code) (C d : ℕ), 0 < C ∧ 0 < d ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      let k := ⌈1 / ε⌉₊
      let δ := 1 / (k : ℚ)
      let W := Lax610153.FastLift.width k
      ∀ {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      (∀ i, validBox a (B i)) → (∀ i, 0 ≤ w i) →
      let S := Lax610153.Faster.rectangles δ a B w
      let N := Lax610153.MainTime.instanceLength B w
      let fuel := Lax610153.BinaryTime.allowance d n W (inputLength δ B w)
      ∃ y t, decodeAnswer n (bits y) = some S ∧ execute fuel p (initial (bits (input δ a B w))) = some (initial (bits y),t) ∧
        t ≤ (max n 2) ^ (2^(C*k*(Nat.log 2 k+1))) * (N+2)^d ∧
        Independent a B S ∧ ∀ U : Family n, Independent a B U →
          (1-ε) * (weight w U : ℝ) ≤ weight w S := by
  obtain ⟨p,C,d,hC,hd,run⟩ := faster_rectangle_accuracy_time_of_grid_dissection faster_dissection_grid
  refine ⟨p,C,d,hC,hd,?_⟩
  intro ε pos less k δ W n a B w ok nn S N fuel
  obtain ⟨y,t,rep,exec,time,ind,quality⟩ := run ε pos less a B w ok nn
  have hk : 0 < k := (machine_rounding pos less).1
  have eq : S = Lax610153.FastTime.select W a B w := by
    unfold S
    rw [faster_rectangles_eq,show accuracy δ = k from on_header hk]
  rw [eq]
  exact ⟨y,t,decode_answer rep,exec,time,ind,quality⟩

end Lax610153Proofs
