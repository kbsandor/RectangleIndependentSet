import Lax610153Proofs.DrawCombine
import Lax610153Proofs.ArcApproaches
import Lax610153Proofs.WindingWalk
import Lax610153Proofs.ChargeExtend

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

/-- Choose the disjoint runs before the protected subset. Every such
subset is realized by a simple arc with the same charged contacts. -/
theorem draw_runs (h : ShellFamily R V F Q) (b : Fin n → Bool) (T : Family n)
    (sub : X ⊆ V)
    (path : boundedWalk (fun i => central (Q i) (h.size i) (b i)) T P (marked P V Q) l x)
    (start : x 0 ∈ freePart P X Q ∩ marked P V Q)
    (finish : x l ∈ freePart P X Q ∩ marked P V Q)
    (runs : Runs (fresh V Q P) Q l x m p q Z) :
    ∃ (G : Finset (Family n)) (U : Family n),
      (G : Set (Family n)).PairwiseDisjoint id ∧ G.biUnion id = U ∧ G.card ≤ m ∧
      U ⊆ fresh V Q P ∧ (∀ A ∈ G, ∃ s, Passage h b T A s) ∧
      (∀ i ∈ U, (Z ∩ boxSet (Q i)).Nonempty) ∧
      ∀ D ⊆ U, ∃ K, Draw P V X Q U D p q (5*m+5*D.card) Z K := by
  induction runs with
  | @last p q link ends =>
    obtain ⟨axis,_,_,new,cross⟩ := source_passage h b T path start.2 finish.2 link ends
    obtain ⟨G,dis,all,few,pass⟩ := charge_single (B := fun A => ∃ s, Passage h b T A s) cross
    refine ⟨G,_,dis,all,few,new,pass,fun _ hi => (Finset.mem_filter.mp hi).2.1,?_⟩
    intro D d
    obtain ⟨K,geom,det⟩ := protect_link h axis d
    exact ⟨K,draw_single h b T sub path start finish link ends d (arc_mono geom (by omega)) det⟩
  | @step p q r s m Z link ends jump rest only ih =>
    obtain ⟨axis,_,_,new,cross⟩ := source_passage h b T path start.2 finish.2 link ends
    obtain ⟨G,H,dis,all,few,freshH,crossH,hit,draw⟩ := ih
    let A := through V Q p q
    have apart := through_join_disjoint h new hit only
    obtain ⟨G',dis',all',few',cross'⟩ := charge_extend G dis all apart
      (B := fun A => ∃ s, Passage h b T A s) crossH cross
    refine ⟨G',A ∪ H,dis',all',by omega,Finset.union_subset new freshH,cross',?_,?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with a | c
      · obtain ⟨z,linkZ,shell⟩ := (Finset.mem_filter.mp a).2.1
        exact ⟨z,Or.inl linkZ,shell⟩
      · obtain ⟨z,inZ,shell⟩ := hit i c
        exact ⟨z,Or.inr inZ,shell⟩
    · intro D incl
      let L := D ∩ A
      let R' := D ∩ H
      have dl : L ⊆ A := Finset.inter_subset_right
      have dr : R' ⊆ H := Finset.inter_subset_right
      have eq : L ∪ R' = D := by
        ext i
        simp only [L,R',Finset.mem_union,Finset.mem_inter]
        exact ⟨fun hh => hh.elim And.left And.left,fun hi =>
          (Finset.mem_union.mp (incl hi)).imp (And.intro hi) (And.intro hi)⟩
      have count : L.card + R'.card = D.card :=
        (Finset.card_union_of_disjoint (apart.mono dl dr)).symm.trans (congrArg Finset.card eq)
      obtain ⟨K,geom,det⟩ := protect_link h axis dl
      have left := draw_single h b T sub path start finish link ends dl geom det
      obtain ⟨J,right⟩ := draw R' dr
      obtain ⟨B,combined⟩ := draw_combine h sub left right ends jump rest only apart dl dr
      rw [eq,show 1+5*L.card+4+(5*m+5*R'.card) = 5*(m+1)+5*D.card by omega] at combined
      exact ⟨B,combined⟩

end Lax610153Proofs
