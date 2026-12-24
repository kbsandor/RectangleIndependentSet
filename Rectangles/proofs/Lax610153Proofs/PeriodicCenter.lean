import Lax610153Proofs.RealMarker
import Lax610153Proofs.Central

namespace Lax610153Proofs
open Lax610153.WindowTests Lax610153.Readings Lax610153.Traversals Lax610153.Copies
open Lax610153.Words Lax610153.Deletions

/-- A sufficiently deep centre of a surviving traversal has a periodic
radius-`10*s` word with a positive period of at most `s`. -/
theorem periodic_center {α : Type} [Fintype α] {m s L : ℕ}
    {R : Fin m → Edge → Edge → Prop} {name : Fin m → Edge → α}
    {v : Fin m} {b : ℕ → Edge} {ret : Fin m → Edge → Option ℤ}
    {c : Lax610153.Deletions.Choice m s (Alphabet s α)}
    (hs : 0 < s) (p : PartialMatching (R v))
    (run : ∀ i, i + 1 < L → R v (b i) (b (i + 1)))
    (clear : ∀ i < L, safe R name ret c v (b i))
    (t : ℕ) (lo : 14 * s ≤ t) (hi : t + 14 * s < L) :
    ∃ q : ℤ, 0 < q ∧ q ≤ s ∧
      HasPeriod (fun j : ℤ => name v (b ((t : ℤ) + j).toNat)) (10 * (s : ℤ)) q := by
  let a (j : ℤ) := b ((t : ℤ) + j).toNat
  let σ (j : ℤ) := name v (a j)
  have actual : chain (R v) a (-(14 * (s : ℤ))) (14 * s) := by
    intro i il iu
    have next : ((t : ℤ) + (i + 1)).toNat = ((t : ℤ) + i).toNat + 1 := by omega
    have inside : ((t : ℤ) + i).toNat + 1 < L := by omega
    simpa only [a, next] using run ((t : ℤ) + i).toNat inside
  have survives (i : ℤ) (mid : i ∈ Set.Icc (-(9 * (s : ℤ))) (9 * s)) :
      ¬ Marked σ s (score s σ (c.priority v)) i := by
    have il := mid.1
    have iu := mid.2
    exact real_marker p actual mid (clear ((t : ℤ) + i).toNat (by omega))
  exact central_period σ s (score s σ (c.priority v)) (by exact_mod_cast hs) survives

end Lax610153Proofs
