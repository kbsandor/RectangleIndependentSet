import Lax610153Proofs.DrawJunction
import Lax610153Proofs.DrawArcJoin
import Lax610153Proofs.GreedyRuns
import Lax610153Proofs.ProtectLink
import Lax610153Proofs.DrawSingle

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
variable {r s : Point} {U D H E : Family n} {K J : Region}

theorem runs_ends (runs : Runs A Q l x m p q Z) :
    ¬related A Q p q ∧ ∀ i ∈ A, p ∉ interior (boxSet (Q i)) ∧ q ∉ interior (boxSet (Q i)) := by
  induction runs with
  | last _ ends => exact ⟨ends.1,ends.2.2.2⟩
  | step _ ends _ rest only ih =>
    have endpoint := (runs_trace rest).2.2
    exact ⟨fun rel => ends.1 (Or.inl (only _ Set.left_mem_uIcc _ endpoint rel).1),
      fun i hi => ⟨(ends.2.2.2 i hi).1,(ih.2 i hi).2⟩⟩

theorem draw_combine {a b : ℕ} (h : ShellFamily R V F Q) (sub : X ⊆ V)
    (left : Draw P V X Q (through V Q p q) D p q a (Set.uIcc p q) K)
    (right : Draw P V X Q H E r s b Z J)
    (ends : tight (fresh V Q P) Q p q) (jump : related (fresh V Q P) Q q r)
    (rest : Runs (fresh V Q P) Q l x m r s Z)
    (only : ∀ z ∈ Set.uIcc p q, ∀ w ∈ Z, related (fresh V Q P) Q z w → z = q ∧ w = r)
    (dis : Disjoint (through V Q p q) H) (d : D ⊆ through V Q p q) (e : E ⊆ H) :
    ∃ B, Draw P V X Q (through V Q p q ∪ H) (D ∪ E) p s (a+4+b) (Set.uIcc p q ∪ Z) B := by
  have qK := (arc_ends left.path).2
  have qSafe (i : Fin n) (hi : i ∈ X) : q ∉ interior (boxSet (Q i)) := by
    intro inside
    have no : i ∉ through V Q p q :=
      fun mem => (Finset.mem_filter.mp mem).2.2.2 (interior_subset inside)
    exact Set.disjoint_left.mp (left.safe i (Finset.mem_sdiff.mpr
      ⟨hi,fun bad => no (Finset.mem_sdiff.mp bad).1⟩)) qK inside
  obtain ⟨other,free⟩ := runs_ends rest
  obtain ⟨M,am,inM,cls,ms⟩ := draw_junction h sub (left.inside qK) jump
    (fun i hi => (ends.2.2.2 i hi).2) (fun i hi => (free i hi).1) qSafe
  have joined := draw_arc_join h left right jump only am cls
  obtain ⟨lft,rgt⟩ := draw_extremes h left right jump only am cls
    (runs_trace rest).2.2 ends.1 other
  refine ⟨_,joined,Set.union_subset (Set.union_subset left.inside inM) right.inside,
    ?_,?_,lft,rgt,?_,?_⟩
  · rintro z ((hk | hm) | hj)
    · obtain ⟨w,hw,rel⟩ := left.near hk
      exact ⟨w,Or.inl hw,rel⟩
    · exact ⟨q,Or.inl Set.right_mem_uIcc,related_symm (cls z hm)⟩
    · obtain ⟨w,hw,rel⟩ := right.near hj
      exact ⟨w,Or.inr hw,rel⟩
  · rintro z ((hk | hm) | hj) mark
    · exact Or.inl (left.marks z hk mark)
    · have eq := related_marked h mark (related_symm (cls z hm))
      exact Or.inl (eq.symm ▸ Set.right_mem_uIcc)
    · exact Or.inr (right.marks z hj mark)
  · intro i hi
    have ix := (Finset.mem_sdiff.mp hi).1
    have iL : i ∈ X \ (through V Q p q \ D) := by
      have cut := (Finset.mem_sdiff.mp hi).2
      apply Finset.mem_sdiff.mpr
      refine ⟨ix,fun j => cut ?_⟩
      obtain ⟨il,nd⟩ := Finset.mem_sdiff.mp j
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ il,fun u =>
        (Finset.mem_union.mp u).elim nd (fun ie => Finset.disjoint_left.mp dis il (e ie))⟩
    have iR : i ∈ X \ (H \ E) := by
      have cut := (Finset.mem_sdiff.mp hi).2
      apply Finset.mem_sdiff.mpr
      refine ⟨ix,fun j => cut ?_⟩
      obtain ⟨ir,ne⟩ := Finset.mem_sdiff.mp j
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ir,fun u =>
        (Finset.mem_union.mp u).elim (fun id => Finset.disjoint_left.mp dis (d id) ir) ne⟩
    exact Disjoint.union_left (Disjoint.union_left (left.safe i iL) (ms i ix)) (right.safe i iR)
  · intro i hi
    rcases Finset.mem_union.mp hi with il | ir
    · obtain ⟨z,zk,zi⟩ := left.hit i il
      exact ⟨z,Or.inl (Or.inl zk),zi⟩
    · obtain ⟨z,zj,zi⟩ := right.hit i ir
      exact ⟨z,Or.inr zj,zi⟩

end Lax610153Proofs
