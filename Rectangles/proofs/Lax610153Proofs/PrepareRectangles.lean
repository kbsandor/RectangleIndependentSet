import Lax610153.PreparedShells
import Lax610153Proofs.RankedShells
import Lax610153Proofs.ChooseDirections
import Lax610153Proofs.WindowScale

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open scoped Classical

open Lax610153.Spines Lax610153.Shells Lax610153.SegmentTrees
open Lax610153.ShellWindows Lax610153.AxisWindows Lax610153.PreparedShells
variable {n : ℕ} {R : Fin n → Box ℕ} {V : Family n} {F : Region} {Q : Fin n → Box ℝ}
variable {h : ShellFamily R V F Q} {w : Fin n → ℚ} {ρ : ℚ} {budget t : ℕ}
variable {k : Fin n → ℤ} {b : Fin n → Bool} {T E U : Family n} {s : Segment}

theorem exceptional_subset (Q : Fin n → Box ℝ) (V : Family n) (t : ℕ)
    (k : Fin n → ℤ) (b : Fin n → Bool) :
    exceptional Q V t k b ⊆ V := by
  intro i hi
  obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨W,hw,mem⟩ := Finset.mem_biUnion.mp h
  have sub := (axis_size _ _ _ _ _ (Finset.mem_filter.mp hw).1).1
  exact (Finset.mem_filter.mp (sub mem)).1

end Lax610153Proofs
