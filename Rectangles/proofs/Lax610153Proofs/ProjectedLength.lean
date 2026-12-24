import Lax610153Proofs.NoReverseSymbol
import Lax610153Proofs.ActualTrace
import Lax610153.Versions

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Paths Lax610153.Availability Lax610153.Versions

/-- If every positive old journey is available, the singleton version
bound limits every moved trace. -/
theorem projected_length {B : Cell} {A : Source B} {m s : ℕ} (r : Record A m s)
    (v : Fin m) (hs : 0 < s)
    (all : ∀ n x y, 0 < n → journey (r.U v) n x y → r.X v x n)
    {F : Lax610153.Walks.System} (proj : Projects F) :
    short (moved F (r.U v)) ((base s) ^ m) := by
  intro n a walk
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨⟨x, y⟩, ⟨_, _, journeyOld⟩, _⟩ :=
      proj.walks (r.U v) n (a 0) (a (n + 1)) (follows_journey walk)
    have available := all (n + 1) x y (Nat.succ_pos n) journeyOld
    have bound := r.bound x (n + 1) {v} (Finset.singleton_nonempty v)
      (fun u hu => (Finset.mem_singleton.mp hu).symm ▸ available)
    simp only [Finset.card_singleton] at bound
    have basePos : 1 ≤ base s := by
      have pos : 0 < s ^ 3 := pow_pos hs 3
      unfold base
      omega
    exact bound.le.trans (Nat.pow_le_pow_right basePos (Nat.sub_le m 1))

/-- The initial level has no journey of positive length. -/
theorem empty_paths {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s}
    (initial : Initial A r) (v : Fin m) (n : ℕ) (x y : Tick)
    (pos : 0 < n) (path : journey (r.U v) n x y) : r.X v x n := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ pos).elim
  | succ n =>
    obtain ⟨z, edge, _⟩ := path
    exact (initial.idle v x (other z) edge).elim

end Lax610153Proofs
