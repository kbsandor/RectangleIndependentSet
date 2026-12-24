import Lax610153.CutConstant
import Lax610153Proofs.FaceBounds
import Lax610153Proofs.BalancedCut
import Lax610153Proofs.PlaceCorridor
import Lax610153Proofs.CorridorFront
import Lax610153Proofs.CorridorWall
import Lax610153Proofs.DirectPartition
import Lax610153Proofs.PartitionShells
import Lax610153.Dissection
import Lax610153.DynamicProgram
import Lax610153.Tabulation

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridIndex Lax610153.IndexTree Lax610153.GridNetwork
open Lax610153.Spines Lax610153.SegmentTrees Lax610153.Shells Lax610153.Winding
open Lax610153.DiskCuts Lax610153.LinkChains Lax610153.Guides

variable {n : ℕ} {R : Fin n → Box ℕ} {V X : Family n} {F P : Region}
  {Q : Fin n → Box ℝ} {S : Fin n → Segment} {T : Family n} {k : ℕ}
open Lax610153.Shortcuts Lax610153.Detours

variable {A : Family n} {l m : ℕ} {x y : ℕ → Point} {p q : Point} {Z : Region}
open Lax610153.Drawing Lax610153.PreparedShells
variable {r s : Point} {U D H E : Family n} {K : Region}
open Lax610153.DiskFaces Lax610153.BoundaryRays Lax610153.Corridors
variable {J : Finset Region}
open Lax610153.Dissection Lax610153.DynamicProgram Lax610153.Tabulation Lax263307.WeightedIndependentSet
variable {N : ℕ}

/-- Direct isolation at a short boundary. The geometric construction
uses the highest current shell and an actual seven-link corridor. -/
theorem corridor_partition (split : DiskSplitting) (rect : ∀ i, proper (R i))
    (h : ShellFamily R V F Q) (disk : IsDisk P) (sub : X ⊆ V)
    (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P) (ne : X.Nonempty)
    (pos : 2 ≤ N) (small : sides P ≤ 224*N) :
    ∃ J Y, Partition R Q (300000*N^2) (256*N) P X ∅ ∅ J Y := by
  obtain ⟨i,hi,e,inside,top,enclosed,clear⟩ := place_corridor rect h disk.1 sub fit ne
  have first : (e.b,e.w) ∈ frontier P := top ⟨⟨le_rfl,e.bc.le⟩,rfl⟩
  have last : (e.c,e.w) ∈ frontier P := top ⟨⟨e.bc.le,le_rfl⟩,rfl⟩
  have diff : (e.b,e.w) ≠ (e.c,e.w) := fun eq => e.bc.ne (congrArg Prod.fst eq)
  have closed : IsClosed (room e) :=
    (isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc)
  have front : wall e ⊆ frontier (room e) := by rw [corridor_front]; exact Set.subset_union_left
  have stored : wall e ⊆ room e := front.trans closed.frontier_subset
  have path := corridor_arc e
  obtain ⟨J,fa⟩ := split disk first last diff path (stored.trans inside)
  obtain ⟨cost,few,_⟩ := face_bounds disk.1 path diff (stored.trans inside) fa
  have limit := face_cost (N := N) (a := sides P) (by omega) (by omega) (by omega) cost
  refine ⟨J,direct_partition h fit hi enclosed clear ?_ stored J fa.ne fa.sub fa.cover fa.apart
    fa.disks fa.conn limit ?_ fa.front fa.avoid ?_ closed rect⟩
  · rw [corridor_front]
    exact Set.union_subset_union Set.Subset.rfl top
  · intro C hc
    have := few C hc
    omega
  · exact Set.disjoint_left.mpr fun _ hw => (front hw).2

/-- A balanced arc with a small enough link budget shortens every
child boundary. Terminal and intermediate boundary contacts are allowed. -/
theorem balanced_partition (split : DiskSplitting) (h : ShellFamily R V F Q)
    (disk : IsDisk P) (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P)
    (bal : balanced P p q) (cut : ArcCut P X Q U D p q m)
    (pos : 2 ≤ N) (large : 224*N < sides P) (cap : sides P ≤ 256*N) (short : m+1 ≤ 7*N) :
    ∃ J Y, Partition R Q (300000*N^2) (256*N) P X U D J Y := by
  obtain ⟨K,path,inside,avoid,hit⟩ := cut
  obtain ⟨J,fa⟩ := split disk bal.1 bal.2.1 bal.2.2.1 path inside
  obtain ⟨cost,_,drop⟩ := face_bounds disk.1 path bal.2.2.1 inside fa
  have limit := face_cost (by omega) cap short cost
  refine ⟨J,shell_partition_from_cut h J fa.ne fa.sub fa.cover fa.apart fa.disks limit cap
    (drop bal (by omega)) fit K fa.front fa.avoid (fun i hi => (avoid i hi).symm) ?_⟩
  intro i hi
  rw [Set.inter_comm]
  exact hit i hi

/-- All metric, counting and rectangle-specific obligations have been
removed. This implication does not assert the residual disk topology. -/
theorem explicit_disk_cuts (split : DiskSplitting) :
    Lax610153.CutConstant.AtCoefficient 300000 := by
  intro n R V F Q rect fr h b T chosen k q pos tree B
  let N := B + q
  have big : 2 ≤ N := by
    have pow : 1 ≤ k^4 := Nat.one_le_pow _ _ pos
    unfold N B
    omega
  have sq : N ≤ N^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  change LocalCuts h b T B q (300000*N^2)
  refine ⟨256*N,by omega,by omega,?_⟩
  intro P X disk inF cap sub fit current count
  by_cases small : sides P ≤ 224*N
  · obtain ⟨J,Y,part⟩ := corridor_partition split rect h disk sub fit
      (Finset.card_pos.mp (by omega)) big small
    refine ⟨∅,∅,by simp,by simp,by simp,by simp,by simp,?_⟩
    intro D d _
    have empty : D = ∅ := Finset.Subset.antisymm d (Finset.empty_subset _)
    exact ⟨J,Y,empty.symm ▸ part⟩
  obtain ⟨p,r,G,U,bal,dis,all,few,new,pass,draw⟩ :=
    balanced_cut h b T disk inF (by omega) sub fit tree
  have bound : (k+3)^2+1 ≤ B := middle_budget k pos
  refine ⟨G,U,dis,all,by omega,new,pass,?_⟩
  intro D d amount
  exact balanced_partition split h disk fit bal (draw D d) big (by omega) cap
    (by unfold N; omega)

theorem disk_cuts_of_splitting (split : DiskSplitting) : DiskCutBound :=
  ⟨300000, by decide, explicit_disk_cuts split⟩

end Lax610153Proofs
