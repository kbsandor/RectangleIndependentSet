import Lax610153.PositionTests
import Lax610153Proofs.GeometricTransfer

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Transfer Lax610153.Predecessor Lax610153.Subdivision
open Lax610153.Children Lax610153.Refinement Lax610153.TimeRanges
open Lax610153.Intervals Lax610153.PositionTests

variable {B : Cell} {A : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
variable {H : Entry → Set ℝ} {J L : Entry × Entry → Set ℝ} {R' : Ranges} {z : Entry × Entry}

theorem arrival_disjoint {V : Ranges} (bnd : Bounded G H J L R' V) :
    ∀ z y, z ∈ links G → y ∈ links G → z.2.1 = y.2.1 →
      V.index z.2 = V.index y.2 → z ≠ y → Disjoint (arrives G J z) (arrives G J y) := by
  rintro ⟨z, ⟨C, i⟩⟩ ⟨y, ⟨K, j⟩⟩ hz hy same idx diff
  change C = K at same
  subst K
  obtain ⟨hc, hi⟩ := active_link hz
  have hj := (active_link hy).2
  have ij : i = j := bnd.current.injective C hc hi hj idx
  exact (diff (link_injective G hz hy (Prod.ext rfl ij))).elim

theorem time_intervals (tr : Transfers G H J) (hz : z ∈ links G) :
    interval (departs A J z) ∧ interval (arrives G J z) := by
  obtain ⟨_, nonempty, _, _, _, _, _, _, form⟩ := tr.intervals z hz
  obtain ⟨a, b, c, d, ab, cd, dep, arr⟩ := form.2.resolve_left nonempty.ne_empty
  exact ⟨⟨a, b, ab, dep⟩, ⟨c, d, cd, arr⟩⟩

end Lax610153Proofs
