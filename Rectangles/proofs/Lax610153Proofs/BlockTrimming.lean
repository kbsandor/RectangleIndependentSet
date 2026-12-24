import Lax610153Proofs.ReturnBlocks
import Lax610153Proofs.ReturnClock

namespace Lax610153Proofs
open Lax610153.Returns
variable {h : ℝ ≃o ℝ} {z x : ℝ} {s : ℕ}
open Lax610153.TimeRanges Lax610153.Orientation Lax610153.Versions
open Lax610153.Schedules Lax610153.Groups Lax610153.Predecessor
open Lax610153.Walks Lax610153.Sweeps Lax610153.Transfer Lax610153.Copies
open Lax610153.Intervals Lax610153.Pieces Lax610153.Tiling
open scoped Classical

/-- One common shift cuts at most a 1/s fraction of the indexed returns,
even with repeated starts. Fixed starts are never cut. -/
theorem trim_actual {ι : Type} {n : ℝ → ℤ} (num : Numbering h n) (hs : 0 < s)
    (V : Finset ι) (time : ι → ℝ) :
    ∃ r : Fin s, s * (V.filter (fun i => h (time i) ∉ block h n s r (time i))).card ≤ V.card := by
  obtain ⟨r,le⟩ := return_loss hs V (fun i => n (time i))
  refine ⟨r,le_trans (Nat.mul_le_mul_left s (Finset.card_le_card ?_)) le⟩
  intro i hi
  obtain ⟨mem,out⟩ := Finset.mem_filter.mp hi
  have moves : h (time i) ≠ time i := fun eq => out (by
    rw [eq]
    exact (block_partition_at r (time i)).1)
  exact Finset.mem_filter.mpr ⟨mem,(leaves_block num r moves).mp out⟩

/-- On one returning itinerary, read all actual returns in one clock
and choose a single block shift for a finite indexed family. -/
theorem itinerary_blocks {ι : Type} {B : Cell} {A : Source B} {m : ℕ}
    (book : Record A m s) (hs : 0 < s)
    (k : ℕ) (a : ℕ → Tick) (run : follows book.P k a) (back : sameCopy (a 0) (a k))
    (V : Finset ι) (w : ι → ℕ → Tick)
    (same : ∀ i ∈ V, follows book.P k (w i) ∧ ∀ j ≤ k, sameCopy (a j) (w i j)) :
    ∃ (f : ℝ ≃o ℝ) (n : ℝ → ℤ) (r : Fin s), piecewise f ∧ Numbering f n ∧
      (∀ b, follows book.P k b → (∀ j ≤ k, sameCopy (a j) (b j)) → f (b 0).1.2 = (b k).1.2) ∧
      (∀ z, (block f n s r z).OrdConnected) ∧
      s * (V.filter (fun i => (w i k).1.2 ∉ block f n s r (w i 0).1.2)).card ≤ V.card := by
  obtain ⟨f,pl,read⟩ := return_extension book k a run back
  obtain ⟨n,num⟩ := return_numbering f
  obtain ⟨r,le⟩ := trim_actual num hs V (fun i => (w i 0).1.2)
  refine ⟨f,n,r,pl,num,read,block_interval num hs r,?_⟩
  refine le_trans (Nat.mul_le_mul_left s (Finset.card_le_card ?_)) le
  intro i hi
  obtain ⟨mem,out⟩ := Finset.mem_filter.mp hi
  obtain ⟨go,agree⟩ := same i mem
  exact Finset.mem_filter.mpr ⟨mem,by rw [read _ go agree]; exact out⟩

end Lax610153Proofs
