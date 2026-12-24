import Lax610153.LinkChains
import Lax610153.DiskCuts
import Lax610153Proofs.ShellApproach
import Lax610153Proofs.PerimeterRoute

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.LinkChains Lax610153.Shells Lax610153.DiskCuts
open scoped Classical

private theorem shell_hits_frontier {P : Region} {Q : Box ℝ} (closed : IsClosed P)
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
  have conn : IsPreconnected (boxSet Q) := isPreconnected_Icc.prod isPreconnected_Icc
  rcases IsPreconnected.subset_or_subset isOpen_interior closed.isOpen_compl dis cover conn
    with within | away
  · exact outside within
  · obtain ⟨z,memP,memQ⟩ := hit
    exact away memQ memP

/-- Every prescribed point reaches the region frontier in at most four
links while staying outside the open interiors of the selected shells. -/
theorem prescribed_reach {n : ℕ} {R : Fin n → Box ℕ} {V X : Family n}
    {F P : Region} {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) (reg : IsRegion P)
    (sub : X ⊆ V) (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P) {p : Point} (mem : p ∈ P)
    (safe : ∀ i ∈ X, p ∉ interior (boxSet (Q i)))
    (pres : p ∈ frontier P ∨ ∃ i ∈ V, i ∉ fresh V Q P ∧ p ∈ boxSet (Q i)) :
    ∃ y ∈ frontier P, reaches (P \ ⋃ i ∈ X, interior (boxSet (Q i))) 4 p y := by
  rcases pres with rim | ⟨i,hi,old,ip⟩
  · refine ⟨p,rim,0,by decide,fun _ => p,?_,rfl,rfl⟩
    intro j hj
    omega
  let S := P \ ⋃ i ∈ X, interior (boxSet (Q i))
  have closed := region_isClosed reg
  have contact : (boxSet (Q i) ∩ frontier P).Nonempty :=
    shell_hits_frontier closed ⟨p,mem,ip⟩
      (fun placed => old (Finset.mem_filter.mpr ⟨hi,placed⟩))
  obtain ⟨m,y,yP,yi,pmAxis,myAxis,pm,my⟩ := shell_approach reg contact ⟨mem,ip⟩
  have avoids {z : Point} (zi : z ∈ boxSet (Q i))
      (except : i ∉ X ∨ z ∉ interior (boxSet (Q i))) :
      z ∉ ⋃ j ∈ X, interior (boxSet (Q j)) := by
    intro hz
    obtain ⟨j,hj,inside⟩ := Set.mem_iUnion₂.mp hz
    by_cases same : i = j
    · subst j
      exact except.elim (fun outside => outside hj) (fun outside => outside inside)
    · exact Set.disjoint_left.mp (h.separate hi (sub hj) same) zi (interior_subset inside)
  refine ⟨y,yP,?_⟩
  by_cases cur : i ∈ X
  · have pSide : p ∈ frontier (boxSet (Q i)) := ⟨subset_closure ip,safe i cur⟩
    have ySide : y ∈ frontier (boxSet (Q i)) :=
      ⟨subset_closure yi,fun inside => yP.2 (interior_mono (fit i cur) inside)⟩
    have useSide : frontier (boxSet (Q i)) ⊆ S := by
      intro z hz
      have c : IsClosed (boxSet (Q i)) := isClosed_Icc.prod isClosed_Icc
      have inBox : z ∈ boxSet (Q i) := c.closure_eq ▸ hz.1
      exact ⟨fit i cur inBox,avoids inBox (Or.inr hz.2)⟩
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
  · have useShell : P ∩ boxSet (Q i) ⊆ S :=
      fun _ hz => ⟨hz.1,avoids hz.2 (Or.inl cur)⟩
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

end Lax610153Proofs
