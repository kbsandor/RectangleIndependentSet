import Lax610153.DiskCuts
import Lax610153Proofs.Comparison

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Shells Lax610153.Dissection Lax610153.DiskCuts

/-- A shell wholly inside a child has not been charged at this cut.
Its ranked rectangle identifies the child to which it was assigned. -/
theorem fresh_child {n : ℕ} {R : Fin n → Box ℕ} {V : Family n} {F P : Region}
    {Q : Fin n → Box ℝ} {W cap : ℕ} {X U D : Family n} {J : Finset Region}
    {Y : Region → Family n} (h : ShellFamily R V F Q) (rect : ∀ i, proper (R i))
    (part : Lax610153.DiskCuts.Partition R Q W cap P X U D J Y)
    (all : fresh V Q P ⊆ X) :
    (J : Set Region).PairwiseDisjoint (fresh V Q) ∧
      ∀ K ∈ J, fresh V Q K ⊆ fresh V Q P \ U ∧ fresh V Q K ⊆ Y K := by
  classical
  have freshInside (K : Region) : fresh V Q K ⊆ inside R K := by
    intro i hi
    have inBox := (Finset.mem_filter.mp hi).2
    exact (mem_inside R).mpr ((h.encloses i).trans
      (interior_mono (inBox.trans interior_subset)))
  have apart (K L : Region) (hK : K ∈ J) (hL : L ∈ J) (ne : K ≠ L) :
      Disjoint (inside R K) (inside R L) :=
    (inside_compatible R rect (part.apart hK hL ne)).1
  refine ⟨fun K hK L hL ne => (apart K L hK hL ne).mono (freshInside K) (freshInside L), ?_⟩
  intro K hK
  have unspent : fresh V Q K ⊆ fresh V Q P \ U := by
    intro i hi
    obtain ⟨orig, shell⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨orig, shell.trans (interior_mono (part.sub K hK))⟩, ?_⟩
    intro charged
    obtain ⟨p, inShell, avoids⟩ := part.touch i charged
    exact avoids K hK (shell inShell)
  refine ⟨unspent, ?_⟩
  intro i hi
  obtain ⟨inParent, notSpent⟩ := Finset.mem_sdiff.mp (unspent hi)
  have remains : i ∈ X \ (U \ D) :=
    Finset.mem_sdiff.mpr ⟨all inParent, fun spent => notSpent (Finset.mem_sdiff.mp spent).1⟩
  obtain ⟨L, hL, inL⟩ := Finset.mem_biUnion.mp (part.survive remains)
  have inSide : i ∈ inside R L := by
    rcases part.next L hL with leaf | deeper
    · exact leaf.2 inL
    · exact (mem_inside R).mpr ((h.encloses i).trans (interior_mono (deeper.1 i inL)))
  have same : K = L := by
    by_contra different
    exact Finset.disjoint_left.mp (apart K L hK hL different) (freshInside K hi) inSide
  exact same.symm ▸ inL

end Lax610153Proofs
