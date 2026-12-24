import Lax610153Proofs.PartitionShells
import Lax610153Proofs.Comparison

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Shells Lax610153.DiskCuts Lax610153.Dissection
open scoped BigOperators

/-- A direct cut isolates the target ranked rectangle. Every other shell
is assigned intact, and no rectangle is charged to this cut. -/
theorem direct_partition {n : ℕ} {R : Fin n → Box ℕ} {V X : Family n}
    {F P H K : Region} {Q : Fin n → Box ℝ} {i : Fin n} {W cap : ℕ}
    (h : ShellFamily R V F Q) (fit : ∀ j ∈ X, boxSet (Q j) ⊆ P) (mem : i ∈ X)
    (enclosed : closed (R i) ⊆ interior H)
    (clear : ∀ j ∈ X, j ≠ i → Disjoint H (boxSet (Q j)))
    (wall : frontier H ⊆ K ∪ frontier P) (inH : K ⊆ H)
    (J : Finset Region) (ne : J.Nonempty) (sub : ∀ C ∈ J, C ⊆ P)
    (cover : ∀ p ∈ P, ∃ C ∈ J, p ∈ C)
    (apart : (J : Set Region).PairwiseDisjoint interior)
    (disks : ∀ C ∈ J, IsDisk C) (conn : ∀ C ∈ J, IsPreconnected (interior C))
    (cost : sides P + (∑ C ∈ J, sides C) ≤ W) (lim : ∀ C ∈ J, sides C ≤ cap)
    (front : ∀ C ∈ J, frontier C ⊆ frontier P ∪ K)
    (avoid : ∀ C ∈ J, Disjoint K (interior C)) (outer : Disjoint K (interior H))
    (hc : IsClosed H) (rect : ∀ j, proper (R j)) :
    ∃ Y, Partition R Q W cap P X ∅ ∅ J Y := by
  classical
  have openCover {A : Region} (inside : A ⊆ interior P) (away : Disjoint A K) :
      ∀ p ∈ A, ∃ C ∈ J, p ∈ interior C := by
    intro p hp
    obtain ⟨C,hC,inC⟩ := cover p (interior_subset (inside hp))
    refine ⟨C,hC,?_⟩
    by_contra out
    rcases front C hC ⟨subset_closure inC,out⟩ with old | onCut
    · exact old.2 (inside hp)
    · exact Set.disjoint_left.mp away hp onCut
  have rankNonempty : (closed (R i)).Nonempty :=
    (Set.nonempty_Icc.mpr (Nat.cast_le.mpr (rect i).1.le)).prod
      (Set.nonempty_Icc.mpr (Nat.cast_le.mpr (rect i).2.le))
  have rankConn : IsPreconnected (closed (R i)) := isPreconnected_Icc.prod isPreconnected_Icc
  have rankInside : closed (R i) ⊆ interior P :=
    (h.encloses i).trans (interior_mono (fit i mem))
  obtain ⟨C₀,⟨hC₀,inC₀⟩,_⟩ := connected_tile rankConn rankNonempty apart
    (openCover rankInside (outer.symm.mono_left enclosed))
  have childInH : interior C₀ ⊆ interior H := by
    have union : interior C₀ ⊆ interior H ∪ Hᶜ := by
      intro p hp
      by_cases inside : p ∈ H
      · left
        by_contra notInterior
        rcases wall ⟨subset_closure inside,notInterior⟩ with onCut | onParent
        · exact Set.disjoint_left.mp (avoid C₀ hC₀) onCut hp
        · exact onParent.2 (interior_mono (sub C₀ hC₀) hp)
      · exact Or.inr inside
    have dis : Disjoint (interior H) Hᶜ :=
      Set.disjoint_left.mpr (fun _ hi ho => ho (interior_subset hi))
    rcases (conn C₀ hC₀).subset_or_subset isOpen_interior hc.isOpen_compl dis union
        with within | outside
    · exact within
    · obtain ⟨p,hp⟩ := rankNonempty
      exact (outside (inC₀ hp) (interior_subset (enclosed hp))).elim
  have assignRest (j : Fin n) (hj : j ∈ X) (different : j ≠ i) :
      ∃ C ∈ J, C ≠ C₀ ∧ boxSet (Q j) ⊆ C := by
    have nonempty : (interior (boxSet (Q j))).Nonempty := by
      rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
      exact (Set.nonempty_Ioo.mpr (h.size j).1).prod (Set.nonempty_Ioo.mpr (h.size j).2)
    have connected : IsPreconnected (interior (boxSet (Q j))) := by
      rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
      exact isPreconnected_Ioo.prod isPreconnected_Ioo
    have separate := clear j hj different
    obtain ⟨C,⟨hC,inner⟩,_⟩ := connected_tile connected nonempty apart
      (openCover (interior_mono (fit j hj)) (separate.symm.mono interior_subset inH))
    have notFirst : C ≠ C₀ := by
      intro eq
      obtain ⟨p,hp⟩ := nonempty
      exact Set.disjoint_left.mp separate
        (interior_subset (childInH (eq ▸ inner hp))) (interior_subset hp)
    refine ⟨C,hC,notFirst,?_⟩
    rw [← box_regular (h.size j)]
    exact closure_minimal (inner.trans interior_subset) (region_isClosed (disks C hC).1)
  let Y (C : Region) := if C = C₀ then {i} else X.filter (fun j => j ≠ i ∧ boxSet (Q j) ⊆ C)
  refine ⟨Y, ⟨ne,sub,cover,apart,disks,cost,?_,by simp,?_,?_⟩⟩
  · intro j hj
    have inX : j ∈ X := by simpa using hj
    by_cases same : j = i
    · subst j
      exact Finset.mem_biUnion.mpr ⟨C₀,hC₀,by simp [Y]⟩
    · obtain ⟨C,hC,notFirst,placed⟩ := assignRest j inX same
      exact Finset.mem_biUnion.mpr ⟨C,hC,by simp [Y,notFirst,inX,same,placed]⟩
  · intro C _ j hj
    by_cases same : C = C₀
    · have eq : j = i := by simpa [Y,same] using hj
      exact eq.symm ▸ mem
    · exact (Finset.mem_filter.mp (by simpa only [Y,if_neg same] using hj)).1
  · intro C hC
    by_cases same : C = C₀
    · subst C
      left
      have single : Y C₀ = {i} := by simp [Y]
      rw [single]
      exact ⟨by simp,Finset.singleton_subset_iff.mpr ((mem_inside R).mpr inC₀)⟩
    · right
      have assigned (j : Fin n) (hj : j ∈ Y C) : j ∈ X ∧ j ≠ i ∧ boxSet (Q j) ⊆ C :=
        Finset.mem_filter.mp (by simpa only [Y,if_neg same] using hj)
      refine ⟨fun j hj => (assigned j hj).2.2,lim C hC,Or.inl ?_⟩
      intro all
      exact (assigned i (all.symm ▸ mem)).2.1 rfl

end Lax610153Proofs
