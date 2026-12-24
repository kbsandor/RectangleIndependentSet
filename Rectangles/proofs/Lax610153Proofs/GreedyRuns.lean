import Lax610153Proofs.FirstShortcut
import Lax610153Proofs.ShortcutSuffix
import Lax610153Proofs.SimpleJoin
import Lax610153.Winding
import Lax610153.Detours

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

theorem runs_trace (runs : Runs A Q l x m p q Z) :
    Z ⊆ trace l x ∧ p ∈ Z ∧ q ∈ Z := by
  induction runs with
  | last link _ =>
    obtain ⟨i,hi,sub⟩ := link
    exact ⟨fun _ hp => ⟨i,hi,sub hp⟩,Set.left_mem_uIcc,Set.right_mem_uIcc⟩
  | step link _ _ _ _ ih =>
    obtain ⟨i,hi,sub⟩ := link
    exact ⟨Set.union_subset (fun _ hp => ⟨i,hi,sub hp⟩) ih.1,
      Or.inl Set.left_mem_uIcc,Or.inr ih.2.2⟩

theorem runs_lift {a : ℕ} (runs : Runs A Q m y a p q Z)
    (links : ∀ i < m, sourceLink l x (y i) (y (i+1))) : Runs A Q l x a p q Z := by
  have lift {u v : Point} (hit : sourceLink m y u v) : sourceLink l x u v := by
    obtain ⟨i,hi,le⟩ := hit
    obtain ⟨j,hj,sub⟩ := links i hi
    exact ⟨j,hj,le.trans sub⟩
  induction runs with
  | last link ends => exact .last (lift link) ends
  | step link ends jump _ only ih => exact .step (lift link) ends jump ih only

/-- First contact with any class represented in the remaining walk,
then the last contact with that class. The suffix loses at least one
link, including when the jump contracts to a point. -/
theorem greedy_runs (h : ShellFamily R V F Q) (sub : A ⊆ V)
    (path : axisChain P l x) (pos : 0 < l) (diff : ¬ related A Q (x 0) (x l))
    (first : ∀ i < l, ∀ z ∈ Set.uIcc (x i) (x (i+1)), related A Q (x 0) z → i = 0 ∧ z = x 0)
    (last : ∀ i < l, ∀ z ∈ Set.uIcc (x i) (x (i+1)), related A Q (x l) z → i+1 = l ∧ z = x l) :
    ∃ a ≤ l, ∃ K, Runs A Q l x a (x 0) (x l) K := by
  induction l using Nat.strong_induction_on generalizing x with
  | h l ih =>
    cases l with
    | zero => omega
    | succ r =>
      by_cases zero : r = 0
      · subst r
        have ne : x 0 ≠ x 1 := fun eq => diff (Or.inl eq)
        exact ⟨1,le_rfl,_,.last ⟨0,pos,Set.Subset.rfl⟩ (tight_of_ends h sub (path 0 pos).1 ne
          (fun z hz f => (first 0 pos z hz f).2) (fun z hz f => (last 0 pos z hz f).2))⟩
      let t := fun i => x (i+1)
      have tailPath : axisChain P r t := fun i hi => path (i+1) (by omega)
      have out : x 0 ∉ hull A Q (trace r t) := by
        rintro ⟨z,⟨i,hi,hz⟩,rel⟩
        have eq := (first (i+1) (by omega) z hz rel).1
        omega
      have hit : x 1 ∈ hull A Q (trace r t) :=
        ⟨x 1,⟨0,by omega,Set.left_mem_uIcc⟩,Or.inl rfl⟩
      have dis : (A : Set (Fin n)).PairwiseDisjoint (fun i => boxSet (Q i)) :=
        fun _ hi _ hj neq => h.separate (sub hi) (sub hj) neq
      obtain ⟨u,onLink,inHull,early,_⟩ :=
        first_shortcut (trace_compact r t) dis (path 0 pos).1 out hit
      have endOut : ¬ related A Q u (t r) := by
        intro same
        have eq := (last 0 pos u onLink (related_symm same)).1
        omega
      have endOnly : ∀ i < r, ∀ z ∈ Set.uIcc (t i) (t (i+1)),
          related A Q (t r) z → i+1 = r ∧ z = t r := by
        intro i hi z hz rel
        obtain ⟨eq,e⟩ := last (i+1) (by omega) z hz rel
        exact ⟨by omega,e⟩
      obtain ⟨d,le,y,dpos,fin,jump,axis,links,start,endY⟩ :=
        shortcut_suffix h sub tailPath inHull endOut endOnly
      have avoid : ¬ related A Q (y 0) (y d) := by
        rw [fin]
        exact fun both => endOut (related_trans h sub jump both)
      obtain ⟨a,ha,K,rest⟩ := ih d (by omega) axis dpos avoid start endY
      rw [fin] at rest
      have tail := runs_lift rest links
      have back : ∀ i < r, sourceLink (r+1) x (t i) (t (i+1)) :=
        fun i hi => ⟨i+1,by omega,Set.Subset.rfl⟩
      obtain ⟨left,smaller⟩ := axis_interval (path 0 pos).1 Set.left_mem_uIcc onLink
      have ends : tight A Q (x 0) u := by
        refine tight_of_ends h sub left (fun eq => out (eq.symm ▸ inHull))
          (fun z hz rel => (first 0 pos z (smaller hz) rel).2) ?_
        intro z hz rel
        obtain ⟨v,vtrace,rv⟩ := inHull
        exact early z hz ⟨v,vtrace,related_trans h sub (related_symm rel) rv⟩
      refine ⟨a+1,by omega,_,.step ⟨0,pos,smaller⟩ ends jump (runs_lift tail back) ?_⟩
      intro z hz w hw same
      have zu := early z hz ⟨w,(runs_trace tail).1 hw,same⟩
      subst z
      obtain ⟨i,hi,onY⟩ := (runs_trace rest).1 hw
      exact ⟨rfl,(start i hi w onY (related_trans h sub (related_symm jump) same)).2⟩

/-- The middle walk need not initially be simple. Loop erasure preserves
the original link supporting each run. Marked endpoints are singleton
classes because every contracted shell is fresh. -/
theorem middle_runs (h : ShellFamily R V F Q) (path : axisChain P l x)
    (start : x 0 ∈ marked P V Q) (finish : x l ∈ marked P V Q) (ne : x 0 ≠ x l) :
    ∃ a ≤ l, ∃ K, Runs (fresh V Q P) Q l x a (x 0) (x l) K := by
  obtain ⟨d,le,y,chain,simple,left,right,links⟩ := erase_loops path
  have diff : y 0 ≠ y d := by rwa [left,right]
  have pos : 0 < d := Nat.pos_of_ne_zero (fun eq => diff (congrArg y eq.symm))
  rw [← left] at start
  rw [← right] at finish
  have first (i : ℕ) (hi : i < d) (z : Point) (hz : z ∈ Set.uIcc (y i) (y (i+1)))
      (rel : related (fresh V Q P) Q (y 0) z) : i = 0 ∧ z = y 0 := by
    have eq := related_marked h start rel
    exact ⟨simple_start simple i hi (eq.symm ▸ hz),eq.symm⟩
  have last (i : ℕ) (hi : i < d) (z : Point) (hz : z ∈ Set.uIcc (y i) (y (i+1)))
      (rel : related (fresh V Q P) Q (y d) z) : i+1 = d ∧ z = y d := by
    have eq := related_marked h finish rel
    exact ⟨simple_end simple i hi (eq.symm ▸ hz),eq.symm⟩
  obtain ⟨a,ha,K,walk⟩ := greedy_runs h (Finset.filter_subset _ _) chain pos
    (fun rel => diff (related_marked h start rel)) first last
  rw [left,right] at walk
  exact ⟨a,ha.trans le,K,runs_lift walk links⟩

end Lax610153Proofs
