import Lax610153.DiskCuts
import Lax610153Proofs.SlabSegments
import Lax610153Proofs.CellLinked

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Shells

/-- A surviving shell avoids every child frontier in its open interior,
so its connected open part belongs to one child. Closedness then places
the entire shell in that child. -/
theorem shell_partition {n : ℕ} {R : Fin n → Box ℕ} {V X U D : Family n}
    {F P : Region} {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) {W cap : ℕ}
    (J : Finset Region) (ne : J.Nonempty) (sub : ∀ K ∈ J, K ⊆ P)
    (cover : ∀ p ∈ P, ∃ K ∈ J, p ∈ K)
    (apart : (J : Set Region).PairwiseDisjoint interior) (disks : ∀ K ∈ J, IsDisk K)
    (cost : sides P + (∑ K ∈ J, sides K) ≤ W) (small : sides P ≤ cap)
    (short : ∀ K ∈ J, sides K < sides P) (fits : ∀ i ∈ X, boxSet (Q i) ⊆ P)
    (safe : ∀ i ∈ X \ (U \ D), ∀ K ∈ J,
      Disjoint (interior (boxSet (Q i))) (frontier K))
    (touch : ∀ i ∈ U, ∃ p ∈ boxSet (Q i), ∀ K ∈ J, p ∉ interior K) :
    ∃ Y, Lax610153.DiskCuts.Partition R Q W cap P X U D J Y := by
  classical
  let A := X \ (U \ D)
  let Y (K : Region) := A.filter fun i => boxSet (Q i) ⊆ K
  have all (i : Fin n) (hi : i ∈ A) : ∃ K ∈ J, boxSet (Q i) ⊆ K := by
    have room : (interior (boxSet (Q i))).Nonempty := by
      rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
      exact (Set.nonempty_Ioo.mpr (h.size i).1).prod (Set.nonempty_Ioo.mpr (h.size i).2)
    have conn : IsPreconnected (interior (boxSet (Q i))) := by
      rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
      exact isPreconnected_Ioo.prod isPreconnected_Ioo
    have openCover (p : Point) (hp : p ∈ interior (boxSet (Q i))) :
        ∃ K ∈ J, p ∈ interior K := by
      obtain ⟨K, hK, inK⟩ := cover p (fits i (Finset.mem_sdiff.mp hi).1 (interior_subset hp))
      refine ⟨K, hK, ?_⟩
      by_contra outside
      exact Set.disjoint_left.mp (safe i hi K hK) hp ⟨subset_closure inK, outside⟩
    obtain ⟨K, ⟨hK, inside⟩, _⟩ := connected_tile conn room apart openCover
    refine ⟨K, hK, ?_⟩
    rw [← box_regular (h.size i)]
    exact closure_minimal (inside.trans interior_subset) (region_isClosed (disks K hK).1)
  refine ⟨Y, ⟨ne, sub, cover, apart, disks, cost, ?_, touch, ?_, ?_⟩⟩
  · intro i hi
    obtain ⟨K, hK, contained⟩ := all i hi
    exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨hi, contained⟩⟩
  · intro K _ i hi
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1
  · intro K hK
    exact Or.inr ⟨fun i hi => (Finset.mem_filter.mp hi).2,
      (short K hK).le.trans small, Or.inr (short K hK)⟩

/-- A single cut set suffices when it avoids surviving open shells,
meets every charged shell, and contains the new frontier of each child.
Inherited frontier points cannot obstruct a shell that lies in the parent. -/
theorem shell_partition_from_cut {n : ℕ} {R : Fin n → Box ℕ} {V X U D : Family n}
    {F P : Region} {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) {W cap : ℕ}
    (J : Finset Region) (ne : J.Nonempty) (sub : ∀ K ∈ J, K ⊆ P)
    (cover : ∀ p ∈ P, ∃ K ∈ J, p ∈ K)
    (apart : (J : Set Region).PairwiseDisjoint interior) (disks : ∀ K ∈ J, IsDisk K)
    (cost : sides P + (∑ K ∈ J, sides K) ≤ W) (small : sides P ≤ cap)
    (short : ∀ K ∈ J, sides K < sides P) (fits : ∀ i ∈ X, boxSet (Q i) ⊆ P)
    (cut : Region) (newFrontier : ∀ K ∈ J, frontier K ⊆ frontier P ∪ cut)
    (outside : ∀ K ∈ J, Disjoint cut (interior K))
    (avoid : ∀ i ∈ X \ (U \ D), Disjoint (interior (boxSet (Q i))) cut)
    (hit : ∀ i ∈ U, (boxSet (Q i) ∩ cut).Nonempty) :
    ∃ Y, Lax610153.DiskCuts.Partition R Q W cap P X U D J Y := by
  apply shell_partition h J ne sub cover apart disks cost small short fits
  · intro i hi K hK
    apply Set.disjoint_left.mpr
    intro p shell boundary
    rcases newFrontier K hK boundary with old | onCut
    · exact old.2 (interior_mono (fits i (Finset.mem_sdiff.mp hi).1) shell)
    · exact Set.disjoint_left.mp (avoid i hi) shell onCut
  · intro i hi
    obtain ⟨p, shell, onCut⟩ := hit i hi
    exact ⟨p, shell, fun K hK => Set.disjoint_left.mp (outside K hK) onCut⟩

end Lax610153Proofs
