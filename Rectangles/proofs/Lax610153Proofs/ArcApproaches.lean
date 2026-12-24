import Lax610153Proofs.ArcBasics
import Lax610153Proofs.ArcContact

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.LinkChains Lax610153.Detours

private theorem reaches_trace_end {P : Region} {k : ℕ} {x : ℕ → Point}
    (chain : axisChain P k x) {z : Point} (hit : z ∈ trace k x) :
    reaches P k z (x k) := by
  obtain ⟨i,hi,hz⟩ := hit
  let path (j : ℕ) := if j = 0 then z else x (i+j)
  refine ⟨k-i,Nat.sub_le _ _,path,?_,rfl,?_⟩
  · intro j hj
    by_cases first : j = 0
    · subst j
      obtain ⟨axis,sub⟩ := axis_interval (chain i hi).1 hz Set.right_mem_uIcc
      exact ⟨axis,sub.trans (chain i hi).2⟩
    · simpa only [path, if_neg first, if_neg (by omega : j+1 ≠ 0), Nat.add_assoc] using
        chain (i+j) (by omega)
  · simp only [path, if_neg (by omega : k-i ≠ 0), show i+(k-i) = k by omega]

/-- A point on an arc can be reached from its start and can reach its
end within the same link budget and containing region. -/
theorem arc_point_routes {P K : Region} {p q z : Point} {m : ℕ}
    (a : arc p q m K) (sub : K ⊆ P) (onArc : z ∈ K) :
    reaches P m p z ∧ reaches P m z q := by
  obtain ⟨k,hk,x,axis,_,first,last,arcSet⟩ := a
  have inRegion : axisChain P k x := fun i hi =>
    ⟨(axis i hi).1,fun _ hit => sub (arcSet ▸ Set.mem_insert_of_mem p ⟨i,hi,hit⟩)⟩
  rw [← arcSet] at onArc
  rcases Set.mem_insert_iff.mp onArc with same | onTrace
  · subst z
    exact ⟨⟨0,Nat.zero_le _,fun _ => p,by simp [axisChain],rfl,rfl⟩,
      ⟨k,hk,x,inRegion,first,last⟩⟩
  · have left := reaches_trace_point inRegion onTrace
    have right := reaches_trace_end inRegion onTrace
    rw [first] at left
    rw [last] at right
    exact ⟨reaches_mono left hk,reaches_mono right hk⟩

private theorem reach_start_inside {P : Region} {p q : Point} {m : ℕ}
    (r : reaches P m p q) (inEnd : q ∈ P) : p ∈ P := by
  obtain ⟨k,_,x,walk,first,last⟩ := r
  by_cases zero : k = 0
  · have eq := first.symm.trans ((congrArg x zero).symm.trans last)
    exact eq.symm ▸ inEnd
  · have here := (walk 0 (Nat.pos_of_ne_zero zero)).2 Set.left_mem_uIcc
    rwa [first] at here

/-- Attach marked approaches to the two ends of an arc. A lower bound
on the distance in links forces the approaches to be disjoint and keeps
each one from meeting the opposite end. -/
theorem append_approaches {P M B K : Region} {p q a b : Point} {l : ℕ}
    (_ab : a ≠ b) (left : reaches (P ∩ M) 4 p a) (right : reaches (P ∩ M) 4 q b)
    (atA : a ∈ P ∩ M) (atB : b ∈ P ∩ M) (far : ¬ reaches P 10 p q)
    (mid : arc a b l K) (inside : K ⊆ B) (sub : P ⊆ B)
    (only : ∀ z ∈ K, z ∈ M → z = a ∨ z = b) :
    ∃ J, arc p q (l+8) J ∧ K ⊆ J ∧ J ⊆ B ∧ J ⊆ K ∪ (P ∩ M) := by
  obtain ⟨A,leftIn,leftArc⟩ := arc_of_reaches (reach_start_inside left atA) left
  obtain ⟨D,rightIn,rightArc⟩ := arc_of_reaches atB (reaches_symm right)
  have aIn : a ∈ A := (arc_ends leftArc).2
  have bIn : b ∈ D := (arc_ends rightArc).1
  have apart : Disjoint A D := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have go := (arc_point_routes leftArc (leftIn.trans Set.inter_subset_left) hz).1
    have leave := (arc_point_routes rightArc (rightIn.trans Set.inter_subset_left) hz').2
    exact far (reaches_mono (reaches_trans go leave) (by decide))
  have initialJoint (z : Point) (hzA : z ∈ A) (hzK : z ∈ K) : z = a := by
    rcases only z hzK (leftIn hzA).2 with same | other
    · exact same
    · exact (Set.disjoint_left.mp apart hzA (other.symm ▸ bIn)).elim
  have finalJoint (z : Point) (hz : z ∈ A ∪ K) (hzD : z ∈ D) : z = b := by
    rcases hz with hx | hx
    · exact (Set.disjoint_left.mp apart hx hzD).elim
    · rcases only z hx (rightIn hzD).2 with other | same
      · exact (Set.disjoint_left.mp apart (other.symm ▸ aIn) hzD).elim
      · exact same
  have route := arc_join (arc_join leftArc mid initialJoint) rightArc finalJoint
  refine ⟨(A ∪ K) ∪ D,arc_mono route (by omega),fun _ h => Or.inl (Or.inr h), ?_, ?_⟩
  · exact Set.union_subset (Set.union_subset (leftIn.trans (Set.inter_subset_left.trans sub)) inside)
      (rightIn.trans (Set.inter_subset_left.trans sub))
  · exact Set.union_subset (Set.union_subset
      (leftIn.trans Set.subset_union_right) Set.subset_union_left) (rightIn.trans Set.subset_union_right)

end Lax610153Proofs
