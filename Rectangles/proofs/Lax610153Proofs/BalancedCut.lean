import Lax610153Proofs.DrawRuns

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

theorem middle_plan (h : ShellFamily R V F Q) (b : Fin n → Bool) (T : Family n)
    (sub : X ⊆ V)
    (mid : middle P V X Q (fun i => central (Q i) (h.size i) (b i)) T k p q) :
    ∃ (G : Finset (Family n)) (U : Family n),
      (G : Set (Family n)).PairwiseDisjoint id ∧ G.biUnion id = U ∧ G.card ≤ (k+3)^2+1 ∧
      U ⊆ fresh V Q P ∧ (∀ A ∈ G, ∃ s, Passage h b T A s) ∧
      ∀ D ⊆ U, ArcCut P X Q U D p q (5*((k+3)^2+1)+5*D.card+8) := by
  obtain ⟨l,le,x,path,ne,a,z,left,right,far⟩ := mid
  obtain ⟨m,ml,Z,runs⟩ := middle_runs h path.1 a.2 z.2 ne
  obtain ⟨G,U,dis,all,few,new,cross,_,draw⟩ := draw_runs h b T sub path a z runs
  refine ⟨G,U,dis,all,few.trans (ml.trans le),new,cross,?_⟩
  intro D d
  obtain ⟨K,drawing⟩ := draw D d
  have only (u : Point) (mem : u ∈ K) (mark : u ∈ marked P V Q) : u = x 0 ∨ u = x l := by
    obtain ⟨i,hi,hu⟩ := (runs_trace runs).1 (drawing.marks u mem mark)
    have endpt : u ∈ ({x i,x (i+1)} : Set Point) := by
      by_contra no
      exact Set.disjoint_left.mp (path.2.1 i hi).2 ⟨hu,no⟩ mark
    rcases Set.mem_insert_iff.mp endpt with rfl' | atEnd
    · by_cases zero : i = 0
      · exact Or.inl (zero ▸ rfl')
      exact (path.2.2 i (by omega) hi (rfl' ▸ mark)).elim
    have eq := Set.mem_singleton_iff.mp atEnd
    by_cases last : i+1 = l
    · exact Or.inr (last ▸ eq)
    exact (path.2.2 (i+1) (by omega) (by omega) (eq ▸ mark)).elim
  obtain ⟨J,joined,keep,inside,part⟩ := append_approaches ne left right a z far
    drawing.path drawing.inside Set.sdiff_subset only
  refine ⟨J,arc_mono joined (by omega),inside,?_,?_⟩
  · intro i hi
    apply Set.disjoint_left.mpr
    intro u hj shell
    rcases part hj with inK | free
    · exact Set.disjoint_left.mp (drawing.safe i hi) inK shell
    · exact free.1.2 (Set.mem_iUnion₂.mpr ⟨i,(Finset.mem_sdiff.mp hi).1,shell⟩)
  · intro i hi
    obtain ⟨u,hk,contact⟩ := drawing.hit i hi
    exact ⟨u,keep hk,contact⟩

/-- The long-boundary geometric construction through line 1184.
The runs and endpoints are independent of the choice of protection.
The bound counts links of the actual simple arc, including approaches,
shortcuts, and detours for every selected shell. -/
theorem balanced_cut (h : ShellFamily R V F Q) (b : Fin n → Bool) (T : Family n)
    (disk : IsDisk P) (inside : P ⊆ F) (large : 32 ≤ sides P) (sub : X ⊆ V)
    (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P)
    (iso : isolates (fun i => central (Q i) (h.size i) (b i)) T F k) :
    ∃ (p q : Point) (G : Finset (Family n)) (U : Family n), balanced P p q ∧
      (G : Set (Family n)).PairwiseDisjoint id ∧ G.biUnion id = U ∧ G.card ≤ (k+3)^2+1 ∧
      U ⊆ fresh V Q P ∧ (∀ A ∈ G, ∃ s, Passage h b T A s) ∧
      ∀ D ⊆ U, ArcCut P X Q U D p q (5*((k+3)^2+1)+5*D.card+8) := by
  obtain ⟨p,q,bal,path⟩ := winding_walk h disk inside large sub fit iso
  rcases path with short | mid
  · have start : p ∈ freePart P X Q := by
      refine ⟨(region_isClosed disk.1).closure_eq ▸ bal.1.1,?_⟩
      intro hit
      obtain ⟨i,hi,pi⟩ := Set.mem_iUnion₂.mp hit
      exact bal.1.2 (interior_mono (fit i hi) pi)
    obtain ⟨K,free,walk⟩ := arc_of_reaches start short
    refine ⟨p,q,∅,∅,bal,by simp,by simp,by simp,by simp,by simp,?_⟩
    intro D _
    refine ⟨K,arc_mono walk (by omega),free.trans Set.sdiff_subset,?_,by simp⟩
    intro i hi
    exact Set.disjoint_left.mpr fun _ hz hq =>
      (free hz).2 (Set.mem_iUnion₂.mpr ⟨i,(Finset.mem_sdiff.mp hi).1,hq⟩)
  obtain ⟨G,U,plan⟩ := middle_plan h b T sub mid
  exact ⟨p,q,G,U,bal,plan⟩

end Lax610153Proofs
