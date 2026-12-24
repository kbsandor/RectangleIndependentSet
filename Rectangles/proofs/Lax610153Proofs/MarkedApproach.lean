import Lax610153Proofs.MakeGuide

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.LinkChains Lax610153.Shells Lax610153.DiskCuts Lax610153.Guides
open scoped Classical

variable {n : ℕ} {R : Fin n → Box ℕ} {V X : Family n} {F P : Region}
variable {Q : Fin n → Box ℝ}

private theorem same_marked_shell (h : ShellFamily R V F Q) {i j : Fin n} (hi : i ∈ V)
    (hj : j ∈ V) {p : Point} (pi : p ∈ boxSet (Q i)) (pj : p ∈ boxSet (Q j)) : i = j := by
  by_contra different
  exact Set.disjoint_left.mp (h.separate hi hj different) pi pj

private theorem old_shell_contact {P : Region} {Q : Box ℝ} (closed : IsClosed P)
    (hit : (P ∩ boxSet Q).Nonempty) (outside : ¬ boxSet Q ⊆ interior P) :
    (boxSet Q ∩ frontier P).Nonempty := by
  by_contra no
  have cover : boxSet Q ⊆ interior P ∪ Pᶜ := by
    intro z hz
    by_cases inside : z ∈ P
    · left
      by_contra boundary
      exact no ⟨z,hz,subset_closure inside,boundary⟩
    · exact Or.inr inside
  have dis : Disjoint (interior P) Pᶜ :=
    Set.disjoint_left.mpr fun _ a b => b (interior_subset a)
  have connected : IsPreconnected (boxSet Q) := isPreconnected_Icc.prod isPreconnected_Icc
  rcases IsPreconnected.subset_or_subset isOpen_interior closed.isOpen_compl dis cover connected
    with within | away
  · exact outside within
  · obtain ⟨z,memP,memQ⟩ := hit
    exact away memQ memP

private theorem marked_shell_approach (h : ShellFamily R V F Q) (reg : IsRegion P) (sub : X ⊆ V)
    (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P) {i : Fin n} (hi : i ∈ V) (old : i ∉ fresh V Q P)
    {p : Point} (mem : p ∈ P ∩ boxSet (Q i)) :
    ∃ y ∈ frontier P, y ∈ boxSet (Q i) ∧
      (p ∈ freePart P X Q → reaches (freePart P X Q ∩ marked P V Q) 4 p y) := by
  have contact : (boxSet (Q i) ∩ frontier P).Nonempty :=
    old_shell_contact (region_isClosed reg) ⟨p,mem⟩
      (fun placed => old (Finset.mem_filter.mpr ⟨hi,placed⟩))
  obtain ⟨m,y,yRim,yBox,pmAxis,myAxis,pm,my⟩ := shell_approach reg contact mem
  have markedBox : boxSet (Q i) ⊆ marked P V Q := fun z hz =>
    Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,old⟩,hz⟩)
  have safe {z : Point} (inBox : z ∈ boxSet (Q i))
      (own : i ∉ X ∨ z ∉ interior (boxSet (Q i))) :
      z ∉ ⋃ j ∈ X, interior (boxSet (Q j)) := by
    intro forbidden
    obtain ⟨j,hj,inside⟩ := Set.mem_iUnion₂.mp forbidden
    have eq := same_marked_shell h hi (sub hj) inBox (interior_subset inside)
    subst j
    exact own.elim (fun notCurrent => notCurrent hj) (fun notInside => notInside inside)
  refine ⟨y,yRim,yBox,fun pFree => ?_⟩
  by_cases current : i ∈ X
  · have pSide : p ∈ frontier (boxSet (Q i)) := ⟨subset_closure mem.2,
      fun inside => pFree.2 (Set.mem_iUnion₂.mpr ⟨i,current,inside⟩)⟩
    have ySide : y ∈ frontier (boxSet (Q i)) :=
      ⟨subset_closure yBox,fun inside => yRim.2 (interior_mono (fit i current) inside)⟩
    have useSide : frontier (boxSet (Q i)) ⊆ freePart P X Q ∩ marked P V Q := by
      intro z hz
      have closed : IsClosed (boxSet (Q i)) := isClosed_Icc.prod isClosed_Icc
      have inBox : z ∈ boxSet (Q i) := closed.closure_eq ▸ hz.1
      exact ⟨⟨fit i current inBox,safe inBox (Or.inr hz.2)⟩,markedBox inBox⟩
    obtain ⟨a,b,c,paAxis,pa,abAxis,ab,bcAxis,bc,cyAxis,cy⟩ :=
      perimeter_route (h.size i) pSide ySide
    let path : ℕ → Point
      | 0 => p
      | 1 => a
      | 2 => b
      | 3 => c
      | _ => y
    refine ⟨4,le_rfl,path,?_,rfl,rfl⟩
    intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact ⟨paAxis,pa.trans useSide⟩
    · exact ⟨abAxis,ab.trans useSide⟩
    · exact ⟨bcAxis,bc.trans useSide⟩
    · exact ⟨cyAxis,cy.trans useSide⟩
  · have useShell : P ∩ boxSet (Q i) ⊆ freePart P X Q ∩ marked P V Q :=
      fun _ hz => ⟨⟨hz.1,safe hz.2 (Or.inl current)⟩,markedBox hz.2⟩
    let path : ℕ → Point
      | 0 => p
      | 1 => m
      | _ => y
    refine ⟨2,by decide,path,?_,rfl,rfl⟩
    intro j hj
    have cases : j = 0 ∨ j = 1 := by omega
    rcases cases with rfl | rfl
    · exact ⟨pmAxis,pm.trans useShell⟩
    · exact ⟨myAxis,my.trans useShell⟩

/-- A marked free point can reach its guide target without leaving the
marked part. Inside an old noncurrent shell use the shell approach.
For a current shell use its marked perimeter. -/
theorem marked_guide_exists (h : ShellFamily R V F Q) (reg : IsRegion P) (sub : X ⊆ V)
    (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P) :
    ∃ y, Guide P V X Q y ∧ ∀ p ∈ freePart P X Q ∩ marked P V Q,
      reaches (freePart P X Q ∩ marked P V Q) 4 p (y p) := by
  have each (p : Point) : ∃ y : Point,
      (p ∈ frontier P → y = p) ∧
      (p ∈ P ∩ marked P V Q → y ∈ frontier P) ∧
      (p ∈ freePart P X Q ∩ marked P V Q → reaches (freePart P X Q ∩ marked P V Q) 4 p y) ∧
      (∀ i ∈ X, p ∈ boxSet (Q i) ∩ marked P V Q → y ∈ boxSet (Q i)) := by
    by_cases atRim : p ∈ frontier P
    · refine ⟨p,fun _ => rfl,fun _ => atRim,?_,fun _ _ hp => hp.1⟩
      intro _
      exact ⟨0,by decide,fun _ => p,by simp [axisChain],rfl,rfl⟩
    by_cases domain : p ∈ P ∩ marked P V Q
    · have onShell : p ∈ ⋃ i ∈ V \ fresh V Q P, boxSet (Q i) := domain.2.resolve_left atRim
      obtain ⟨i,hi,pBox⟩ := Set.mem_iUnion₂.mp onShell
      obtain ⟨iV,old⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨q,qRim,qBox,route⟩ := marked_shell_approach h reg sub fit iV old ⟨domain.1,pBox⟩
      refine ⟨q,fun hRim => (atRim hRim).elim,fun _ => qRim,fun hp => route hp.1,?_⟩
      intro j hj jp
      exact same_marked_shell h iV (sub hj) pBox jp.1 ▸ qBox
    · exact ⟨p,fun _ => rfl,fun hp => (domain hp).elim,
        fun hp => (domain ⟨hp.1.1,hp.2⟩).elim,fun _ _ hp => hp.1⟩
  choose y hy using each
  refine ⟨y, ⟨fun p => (hy p).1, fun p => (hy p).2.1, ?_,
    fun i hi p => (hy p).2.2.2 i hi⟩, fun p => (hy p).2.2.1⟩
  intro p hp
  obtain ⟨k,hk,route,links,start,finish⟩ := (hy p).2.2.1 hp
  exact ⟨k,hk,route,fun j hj => ⟨(links j hj).1,(links j hj).2.trans Set.inter_subset_left⟩,
    start,finish⟩

end Lax610153Proofs
