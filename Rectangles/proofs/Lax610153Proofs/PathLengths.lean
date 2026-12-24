import Lax610153Proofs.StripExhaustion
import Lax610153Proofs.NoReverseSymbol
import Lax610153Proofs.OldSubwalk

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Strips Lax610153.Availability

private theorem score_at_stop_distance {m : ℕ} {F : Lax610153.Walks.System}
    {U : Systems m} {X : ListOfWalks m} {p : Scores m} {w : Tick → Fin m} {v : Fin m}
    (proj : Projects F) (pair : Paired (moved F (U v))) (len : Lengths F U X p w)
    (all : ∀ k x y, 0 < k → journey (U v) k x y → X v x k)
    {n : ℕ} {a : ℕ → Tick} (done : complete (moved F (U v)) n a) (i : ℕ) (hi : i ≤ n) :
    p v (a i) = n - i := by
  apply le_antisymm
  · by_cases zero : p v (a i) = 0
    · omega
    have enabled := (len.exact v (a i) (p v (a i))).mp le_rfl
    obtain ⟨⟨y, run⟩, _⟩ := enabled (p v (a i)) (Nat.pos_of_ne_zero zero) le_rfl
    obtain ⟨b, trace, start, _⟩ := journey_run run
    have bound := (trace_suffix pair done trace hi start).1
    omega
  · apply (len.exact v (a i) (n - i)).mpr
    intro k pos within
    have trace : follows (moved F (U v)) k (fun j => a (i + j)) := by
      intro j hj
      have edge := done.1 (i + j) (by omega)
      simpa only [Nat.add_assoc] using edge
    have run : journey (moved F (U v)) k (a i) (a (i + k)) := by
      simpa only [Nat.add_zero] using follows_journey trace
    refine ⟨⟨_, run⟩, ?_⟩
    cases k with
    | zero => exact (Nat.not_lt_zero _ pos).elim
    | succ k =>
      obtain ⟨⟨x, y⟩, ⟨transfer, _, projected⟩, _⟩ := proj.walks (U v) k _ _ run
      exact ⟨x, transfer, all (k + 1) x y pos projected⟩

/-- The two copies at each position record the exact distances to the two stops. -/
theorem path_scores {m : ℕ} {F : Lax610153.Walks.System} {U : Systems m} {X : ListOfWalks m}
    {p : Scores m} {w : Tick → Fin m} {v : Fin m} {u : Strip}
    (proj : Projects F) (pair : Paired (moved F (U v))) (len : Lengths F U X p w)
    (all : ∀ k x y, 0 < k → journey (U v) k x y → X v x k)
    (h : Path (moved F (U v)) u) (x : Tick) (hx : x ∈ u.start) (i : ℕ) (hi : i ≤ u.len) :
    p v (u.route x i) = u.len - i ∧ p v (other (u.route x i)) = i := by
  have trace := h.trace x hx
  have back := score_at_stop_distance proj pair len all (reverse_complete pair trace)
    (u.len - i) (Nat.sub_le _ _)
  have backIndex : u.len - (u.len - i) = i := by omega
  exact ⟨score_at_stop_distance proj pair len all trace i hi,
    by simpa only [flipPath, backIndex] using back⟩

end Lax610153Proofs
