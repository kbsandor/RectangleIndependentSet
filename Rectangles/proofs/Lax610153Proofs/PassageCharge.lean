import Lax610153.DiskCuts
import Lax610153Proofs.PassageLong
import Lax610153Proofs.DetourCharge

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open scoped Classical

open Lax610153.Spines Lax610153.Shells Lax610153.SegmentTrees
open Lax610153.ShellWindows Lax610153.AxisWindows Lax610153.PreparedShells
variable {n : ℕ} {R : Fin n → Box ℕ} {V : Family n} {F : Region} {Q : Fin n → Box ℝ}
variable {h : ShellFamily R V F Q} {w : Fin n → ℚ} {ρ : ℚ} {budget t : ℕ}
variable {k : Fin n → ℤ} {b : Fin n → Bool} {T E U : Family n} {s : Segment}

/-- One selection of up to 100 B t r detours across all runs pays
the charge of TeX 1214–1228. Geometry is needed separately to realize
the selected detours. -/
theorem passage_charge (p : Prepared h w ρ budget t k b T E)
    (r : ℕ) (hr : 0 < r) (B : ℕ) (runs : Finset (Family n))
    (disj : (runs : Set (Family n)).PairwiseDisjoint id) (cover : runs.biUnion id = U)
    (few : runs.card ≤ 3*B) (cross : ∀ X ∈ runs, ∃ s, Passage h b T X s) :
    ∃ D ⊆ U, D.card ≤ 100*B*t*r ∧
      (∀ i ∈ U \ D, ∀ j ∈ D, w i ≤ w j) ∧
      (∑ i ∈ U \ D, w i) ≤
        16 * (∑ i ∈ U ∩ E, w i) + 1/(2*(r : ℚ)) * ∑ i ∈ U, w i := by
  apply detour_charge runs U E w k t B r hr _ disj cover few
  · intro X hx
    obtain ⟨s,g⟩ := cross X hx
    exact passage_long p g
  intro i hi
  rw [← cover] at hi
  obtain ⟨X,hx,mem⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨s,g⟩ := cross X hx
  exact p.dyadic i (g.sub mem)

end Lax610153Proofs
