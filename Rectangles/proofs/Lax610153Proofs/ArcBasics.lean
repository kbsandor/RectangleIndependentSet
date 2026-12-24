import Lax610153.Detours
import Lax610153Proofs.SimpleJoin
import Lax610153Proofs.PerimeterRoute

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.LinkChains Lax610153.Detours

variable {p q r : Point} {m l : ℕ} {K J : Region}

/-- Both endpoints belong to the arc, including an arc with no links. -/
theorem arc_ends (a : arc p q m K) : p ∈ K ∧ q ∈ K := by
  obtain ⟨k,_,x,_,_,first,last,traceEq⟩ := a
  rw [← traceEq]
  refine ⟨Set.mem_insert _ _,?_⟩
  by_cases zero : k = 0
  · exact Set.mem_insert_iff.mpr (Or.inl (last.symm.trans ((congrArg x zero).trans first)))
  · refine Set.mem_insert_of_mem _ ⟨k-1,by omega,?_⟩
    rw [show k-1+1 = k by omega, last]
    exact Set.right_mem_uIcc

/-- A larger link budget also permits the same arc. -/
theorem arc_mono (a : arc p q m K) (le : m ≤ l) : arc p q l K := by
  obtain ⟨k,hk,x,axis,simple,first,last,traceEq⟩ := a
  exact ⟨k,hk.trans le,x,axis,simple,first,last,traceEq⟩

/-- Arcs whose traces meet only at their shared endpoint can be joined. -/
theorem arc_join (a : arc p q m K) (b : arc q r l J)
    (only : ∀ z ∈ K, z ∈ J → z = q) : arc p r (m+l) (K ∪ J) := by
  have meeting : q ∈ K := (arc_ends a).2
  obtain ⟨k,hk,x,xAxis,xSimple,xFirst,xLast,xTrace⟩ := a
  obtain ⟨j,hj,y,yAxis,ySimple,yFirst,yLast,yTrace⟩ := b
  have joint := xLast.trans yFirst.symm
  have separated : ∀ z ∈ trace k x, z ∈ trace j y → z = x k := by
    intro z hx hy
    exact (only z (xTrace ▸ Set.mem_insert_of_mem p hx)
      (yTrace ▸ Set.mem_insert_of_mem q hy)).trans xLast.symm
  have inFirst : q = p ∨ q ∈ trace k x := by
    simpa only [← xTrace, Set.mem_insert_iff] using meeting
  refine ⟨k+j,Nat.add_le_add hk hj,joinChain k x y,chain_join xAxis yAxis joint,
    simple_join joint xSimple ySimple separated, ?_, ?_, ?_⟩
  · exact (join_chain_left (Nat.zero_le k)).trans xFirst
  · rw [join_chain_right joint (Nat.le_add_right k j), show k+j-k = j by omega]
    exact yLast
  · rw [chain_join_trace joint, ← xTrace, ← yTrace]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_union]
    constructor
    · tauto
    · rintro ((rfl | hx) | rfl | hy)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hx)
      · exact inFirst.imp_right Or.inl
      · exact Or.inr (Or.inr hy)

/-- An axis interval is an arc with at most one link. -/
theorem arc_straight (axis : aligned p q) : arc p q 1 (Set.uIcc p q) := by
  by_cases same : p = q
  · subst q
    refine ⟨0,by decide,fun _ => p,by simp [axisChain],by simp [simpleChain],rfl,rfl,?_⟩
    simp [trace]
  · let x (i : ℕ) := if i = 0 then p else q
    refine ⟨1,le_rfl,x,?_,?_,rfl,rfl,?_⟩
    · intro i hi
      have zero : i = 0 := by omega
      subst i
      exact ⟨axis,Set.subset_univ _⟩
    · constructor
      · intro i hi
        have zero : i = 0 := by omega
        subst i
        exact same
      · intro i j hlt hlt'
        omega
    · have traceEq : trace 1 x = Set.uIcc p q := by
        ext z
        constructor
        · rintro ⟨i,hi,mem⟩
          have zero : i = 0 := by omega
          subst i
          exact mem
        · exact fun hz => ⟨0,by decide,hz⟩
      rw [traceEq, Set.insert_eq_of_mem Set.left_mem_uIcc]

/-- Loop erasure turns a reachable path into a simple arc in the same
region with no increase in its link budget. -/
theorem arc_of_reaches {P : Region} (start : p ∈ P) (r : reaches P m p q) :
    ∃ K ⊆ P, arc p q m K := by
  obtain ⟨n,hn,x,path,first,last⟩ := r
  obtain ⟨k,hk,y,inside,simple,yFirst,yLast,_⟩ := erase_loops path
  let K := insert p (trace k y)
  refine ⟨K, ?_, k,hk.trans hn,y,fun i hi => ⟨(inside i hi).1,Set.subset_univ _⟩,
    simple,yFirst.trans first,yLast.trans last,rfl⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | ⟨i,hi,hit⟩
  · exact start
  · exact (inside i hi).2 hit

/-- Contacts on the boundary of a proper box have a perimeter arc with
at most four links. -/
theorem arc_perimeter {B : Box ℝ} (ok : proper B)
    (a : p ∈ frontier (boxSet B)) (b : q ∈ frontier (boxSet B)) :
    ∃ K ⊆ frontier (boxSet B), arc p q 4 K := by
  obtain ⟨u,v,w,puAxis,pu,uvAxis,uv,vwAxis,vw,wqAxis,wq⟩ := perimeter_route ok a b
  apply arc_of_reaches a
  let x : ℕ → Point
    | 0 => p
    | 1 => u
    | 2 => v
    | 3 => w
    | _ => q
  refine ⟨4,le_rfl,x,?_,rfl,rfl⟩
  intro i hi
  have inRange : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases inRange with rfl | rfl | rfl | rfl
  · exact ⟨puAxis,pu⟩
  · exact ⟨uvAxis,uv⟩
  · exact ⟨vwAxis,vw⟩
  · exact ⟨wqAxis,wq⟩

end Lax610153Proofs
