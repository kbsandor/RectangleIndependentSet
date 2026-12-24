import Lax610153.Pairings
import Lax610153Proofs.TransferHulls

namespace Lax610153Proofs
open Lax610153.Extensions Lax610153.Groups Lax610153.Ports Lax610153.PanelLemma
open Lax610153.Transfer Lax610153.Pairings

variable {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
variable {U : Set (Set Cell)} {P : Set Cell → Set Rod}

/-- Count overlaps on opposite sides of new spines by reversing the
physical side of one family in the keyed interval overlay. -/
theorem opposite_count (N : Set Rod) (til : PanelTiling B D M E F U P) :
    (opposite N U P).Finite ∧ (opposite N U P).ncard ≤ 4 * U.ncard := by
  obtain ⟨fin, bound⟩ := entries_bound til
  let flip (p : Rod × Bool) : Rod × Bool := (p.1, !p.2)
  have flip_injective : Function.Injective flip := by
    intro a b h
    have sides : (!a.2) = (!b.2) := congrArg Prod.snd h
    have rods : (flip a).1 = (flip b).1 := congrArg Prod.fst h
    exact Prod.ext rods (by simpa using congrArg Bool.not sides)
  let reverse (z : Entry) := flip (physical z)
  let I (z : Entry) := interior (port z.1 z.2)
  let pairs : Set (Entry × Entry) :=
    {z | z.1 ∈ entries U P ∧ z.2 ∈ entries U P ∧ physical z.1 = reverse z.2 ∧
      (I z.1 ∩ I z.2).Nonempty}
  have included : opposite N U P ⊆ pairs := by
    rintro z ⟨hz₁, hz₂, rod, _, pos, neg, overlaps⟩
    refine ⟨hz₁, hz₂, Prod.ext rod ?_, overlaps⟩
    change (physical z.1).2 = !(physical z.2).2
    simp [pos, neg]
  have finitePairs : pairs.Finite := (fin.prod fin).subset fun _ h => ⟨h.1, h.2.1⟩
  have intervals (z : Entry) (hz : z ∈ entries U P) :
      ∃ l r, l < r ∧ I z = Set.Ioo l r := by
    obtain ⟨l, r, lt, eq⟩ := (til.portData z.1 hz.1 z.2 hz.2).2.1
    refine ⟨l, r, lt, ?_⟩
    change interior (port z.1 z.2) = Set.Ioo l r
    rw [eq, interior_Icc]
  have counted : pairs.ncard ≤ (entries U P).ncard + (entries U P).ncard :=
    keyed_overlay fin fin I I physical reverse intervals intervals (entries_apart til)
      (fun z w hz hw same ne => entries_apart til z w hz hw (flip_injective same) ne)
  refine ⟨finitePairs.subset included, (Set.ncard_le_ncard included finitePairs).trans
    (counted.trans ?_)⟩
  omega

end Lax610153Proofs
