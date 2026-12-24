import Lax610153.Guides
import Lax610153Proofs.PrescribedReach
import Lax610153Proofs.PerimeterRoute

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.LinkChains Lax610153.Shells Lax610153.DiskCuts Lax610153.Guides
open scoped Classical

variable {n : ℕ} {R : Fin n → Box ℕ} {V X : Family n} {F P : Region}
variable {Q : Fin n → Box ℝ}

private theorem shell_index (h : ShellFamily R V F Q) {i j : Fin n} (hi : i ∈ V)
    (hj : j ∈ V) {p : Point} (pi : p ∈ boxSet (Q i)) (pj : p ∈ boxSet (Q j)) : i = j := by
  by_contra diff
  exact Set.disjoint_left.mp (h.separate hi hj diff) pi pj

private theorem side_contact {i : Fin n} (fit : boxSet (Q i) ⊆ P) {p : Point}
    (hp : p ∈ boxSet (Q i)) (rim : p ∈ frontier P) : p ∈ frontier (boxSet (Q i)) :=
  ⟨subset_closure hp, fun inside => rim.2 (interior_mono fit inside)⟩

private theorem perimeter_in_free (h : ShellFamily R V F Q) (sub : X ⊆ V)
    {i : Fin n} (hi : i ∈ X) (fit : boxSet (Q i) ⊆ P) {p q : Point}
    (hp : p ∈ frontier (boxSet (Q i))) (hq : q ∈ frontier (boxSet (Q i))) :
    reaches (freePart P X Q) 4 p q := by
  have route : frontier (boxSet (Q i)) ⊆ freePart P X Q := by
    intro z hz
    have closed : IsClosed (boxSet (Q i)) := isClosed_Icc.prod isClosed_Icc
    have hz' : z ∈ boxSet (Q i) := closed.closure_eq ▸ hz.1
    refine ⟨fit hz',?_⟩
    intro hit
    obtain ⟨j,hj,inside⟩ := Set.mem_iUnion₂.mp hit
    have eq := shell_index h (sub hi) (sub hj) hz' (interior_subset inside)
    exact hz.2 (eq.symm ▸ inside)
  obtain ⟨a,b,c,paAxis,pa,abAxis,ab,bcAxis,bc,cqAxis,cq⟩ := perimeter_route (h.size i) hp hq
  let path : ℕ → Point
    | 0 => p
    | 1 => a
    | 2 => b
    | 3 => c
    | _ => q
  refine ⟨4,le_rfl,path,?_,rfl,rfl⟩
  intro j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact ⟨paAxis,pa.trans route⟩
  · exact ⟨abAxis,ab.trans route⟩
  · exact ⟨bcAxis,bc.trans route⟩
  · exact ⟨cqAxis,cq.trans route⟩

/-- Two boundary contacts with a current shell can be joined along its
perimeter while avoiding the open interiors of current shells. -/
theorem perimeter_free (h : ShellFamily R V F Q) (_reg : IsRegion P) (sub : X ⊆ V)
    (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P) {i : Fin n} (hi : i ∈ X) {p q : Point}
    (hp : p ∈ boxSet (Q i) ∩ frontier P) (hq : q ∈ boxSet (Q i) ∩ frontier P) :
    reaches (freePart P X Q) 4 p q :=
  perimeter_in_free h sub hi (fit i hi) (side_contact (fit i hi) hp.1 hp.2)
    (side_contact (fit i hi) hq.1 hq.2)

/-- Each marked point has a boundary target. Boundary points are fixed.
For points on a current shell the chosen target lies on that shell,
including when the starting point has no free approach. -/
theorem guide_exists (h : ShellFamily R V F Q) (reg : IsRegion P) (sub : X ⊆ V)
    (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P) : ∃ y, Guide P V X Q y := by
  have each (p : Point) : ∃ y : Point,
      (p ∈ frontier P → y = p) ∧
      (p ∈ P ∩ marked P V Q → y ∈ frontier P) ∧
      (p ∈ freePart P X Q ∩ marked P V Q → reaches (freePart P X Q) 4 p y) ∧
      (∀ i ∈ X, p ∈ boxSet (Q i) ∩ marked P V Q → y ∈ boxSet (Q i)) := by
    by_cases atRim : p ∈ frontier P
    · refine ⟨p,fun _ => rfl,fun _ => atRim,?_,fun _ _ hp => hp.1⟩
      intro _
      refine ⟨0,by decide,fun _ => p,?_,rfl,rfl⟩
      intro k hk
      omega
    by_cases domain : p ∈ P ∩ marked P V Q
    · have onShell : p ∈ ⋃ i ∈ V \ fresh V Q P, boxSet (Q i) := domain.2.resolve_left atRim
      obtain ⟨i,hi,pBox⟩ := Set.mem_iUnion₂.mp onShell
      obtain ⟨iV,old⟩ := Finset.mem_sdiff.mp hi
      have only (j : Fin n) (hj : j ∈ X) (pJ : p ∈ boxSet (Q j)) : i = j :=
        shell_index h iV (sub hj) pBox pJ
      by_cases cur : i ∈ X
      · have outside : ¬ boxSet (Q i) ⊆ interior P :=
          fun sub => old (Finset.mem_filter.mpr ⟨iV,sub⟩)
        obtain ⟨y,yQ,yOut⟩ := Set.not_subset.mp outside
        have yRim : y ∈ frontier P := ⟨subset_closure (fit i cur yQ),yOut⟩
        refine ⟨y,fun atRim' => (atRim atRim').elim,fun _ => yRim,?_,?_⟩
        · intro pFree
          have side : p ∈ frontier (boxSet (Q i)) := by
            refine ⟨subset_closure pBox,?_⟩
            intro inside
            exact pFree.1.2 (Set.mem_iUnion₂.mpr ⟨i,cur,inside⟩)
          exact perimeter_in_free h sub cur (fit i cur) side (side_contact (fit i cur) yQ yRim)
        · intro j hj pj
          exact only j hj pj.1 ▸ yQ
      · have safe : ∀ j ∈ X, p ∉ interior (boxSet (Q j)) :=
          fun j hj pj => cur (only j hj (interior_subset pj) ▸ hj)
        obtain ⟨y,yr,walk⟩ := prescribed_reach h reg sub fit domain.1 safe
          (Or.inr ⟨i,iV,old,pBox⟩)
        exact ⟨y,fun hr => (atRim hr).elim,fun _ => yr,fun _ => walk,
          fun j hj pj => (cur (only j hj pj.1 ▸ hj)).elim⟩
    · exact ⟨p,fun _ => rfl,fun hp => (domain hp).elim,
        fun hp => (domain ⟨hp.1.1,hp.2⟩).elim,fun _ _ hp => hp.1⟩
  choose y hy using each
  exact ⟨y,⟨fun p => (hy p).1,fun p => (hy p).2.1,
    fun p => (hy p).2.2.1,fun i hi p => (hy p).2.2.2 i hi⟩⟩

end Lax610153Proofs
