import Lax610153.Winding
import Mathlib.Topology.Order.Compact

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions
open Lax610153.Winding Lax610153.BoundaryTime
open scoped Classical

/-- The two closed boundary arcs between a balanced pair contain
many corner times away from their common endpoints. Each count is
witnessed by corners outside the other arc. -/
theorem balance_intervals {P : Region} {p q : Point} (bal : balanced P p q) :
    ∃ (A B : Region) (t : Point → ℝ) (L H : Finset ℝ),
      IsClosed A ∧ IsClosed B ∧ A ∪ B = frontier P ∧ A ∩ B = {p,q} ∧
      IsPreconnected A ∧ IsPreconnected B ∧ sides P ≤ 16 * L.card ∧
      sides P ≤ 16 * H.card ∧
      (∀ u ∈ L, ∃ z ∈ corners P, t z.1 = u ∧ z.1 ∉ A) ∧
      (∀ u ∈ H, ∃ z ∈ corners P, t z.1 = u ∧ z.1 ∉ B) := by
  obtain ⟨hp,hq,_,γ,t,D,cont,ends,inj,image,clock,atCorner,sizeBetween,sizeOutside⟩ := bal
  let l := min (t p) (t q)
  let r := max (t p) (t q)
  let A := γ '' Set.Icc l r
  let B := γ '' (Set.Icc 0 l ∪ Set.Icc r 1)
  let L := D.filter fun u => u < l ∨ r < u
  let H := D.filter fun u => l < u ∧ u < r
  have l0 : 0 ≤ l := le_min (clock p hp).1.1 (clock q hq).1.1
  have lr : l ≤ r := min_le_max
  have r1 : r < 1 := max_lt (clock p hp).1.2 (clock q hq).1.2
  have subA : Set.Icc l r ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ h => ⟨l0.trans h.1,h.2.trans r1.le⟩
  have subLeft : Set.Icc 0 l ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ h => ⟨h.1,h.2.trans (lr.trans r1.le)⟩
  have subRight : Set.Icc r 1 ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ h => ⟨(l0.trans lr).trans h.1,h.2⟩
  have subB := Set.union_subset subLeft subRight
  have closedA : IsClosed A := (isCompact_Icc.image_of_continuousOn (cont.mono subA)).isClosed
  have closedB : IsClosed B :=
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (cont.mono subB)).isClosed
  have frontA : A ⊆ frontier P := image ▸ Set.image_mono subA
  have frontB : B ⊆ frontier P := image ▸ Set.image_mono subB
  have cover : A ∪ B = frontier P := by
    refine (Set.union_subset frontA frontB).antisymm ?_
    intro z hz
    rw [← image] at hz
    obtain ⟨s,hs,rfl⟩ := hz
    by_cases low : s ≤ l
    · exact Or.inr ⟨s,Or.inl ⟨hs.1,low⟩,rfl⟩
    by_cases high : r ≤ s
    · exact Or.inr ⟨s,Or.inr ⟨high,hs.2⟩,rfl⟩
    exact Or.inl ⟨s,⟨(lt_of_not_ge low).le,(lt_of_not_ge high).le⟩,rfl⟩
  have timeA {z : Point} (hz : z ∈ A) : t z ∈ Set.Icc l r := by
    have loc := clock z (frontA hz)
    obtain ⟨s,hs,eq⟩ := hz
    have same : t z = s := inj loc.1 ⟨l0.trans hs.1,hs.2.trans_lt r1⟩ (loc.2.trans eq.symm)
    exact same.symm ▸ hs
  have timeB {z : Point} (hz : z ∈ B) : t z ∈ Set.Icc 0 l ∪ Set.Icc r 1 := by
    have loc := clock z (frontB hz)
    obtain ⟨s,hs,eq⟩ := hz
    have range := subB hs
    rcases range.2.lt_or_eq with before | rfl
    · have same : t z = s := inj loc.1 ⟨range.1,before⟩ (loc.2.trans eq.symm)
      exact same.symm ▸ hs
    · have same : t z = 0 := inj loc.1 ⟨le_rfl,zero_lt_one⟩
        (loc.2.trans (eq.symm.trans ends.symm))
      exact same.symm ▸ (Or.inl ⟨le_rfl,l0⟩ : 0 ∈ Set.Icc 0 l ∪ Set.Icc r 1)
  have meet : A ∩ B = {γ l,γ r} := by
    ext z
    constructor
    · intro hz
      have u := timeA hz.1
      have value := (clock z (frontA hz.1)).2
      rcases timeB hz.2 with lo | hi
      · have same := le_antisymm lo.2 u.1
        exact Set.mem_insert_iff.mpr (Or.inl (value.symm.trans (congrArg γ same)))
      · have same := le_antisymm u.2 hi.1
        exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (value.symm.trans (congrArg γ same)))
    · intro hz
      rcases (Set.mem_insert_iff.mp hz) with rfl | right
      · exact ⟨⟨l,⟨le_rfl,lr⟩,rfl⟩,⟨l,Or.inl ⟨l0,le_rfl⟩,rfl⟩⟩
      · obtain rfl := Set.mem_singleton_iff.mp right
        exact ⟨⟨r,⟨lr,le_rfl⟩,rfl⟩,⟨r,Or.inr ⟨le_rfl,r1.le⟩,rfl⟩⟩
  have pair : {γ l,γ r} = ({p,q} : Region) := by
    rcases le_total (t p) (t q) with pq | qp
    · simp only [l,r,min_eq_left pq,max_eq_right pq,(clock p hp).2,(clock q hq).2]
    · simp only [l,r,min_eq_right qp,max_eq_left qp,(clock p hp).2,(clock q hq).2,Set.pair_comm q p]
  have connA : IsPreconnected A := isPreconnected_Icc.image γ (cont.mono subA)
  have connB : IsPreconnected B := by
    change IsPreconnected (γ '' (Set.Icc 0 l ∪ Set.Icc r 1))
    rw [Set.image_union]
    apply IsPreconnected.union' _ (isPreconnected_Icc.image γ (cont.mono subLeft))
      (isPreconnected_Icc.image γ (cont.mono subRight))
    exact ⟨γ 0,⟨0,⟨le_rfl,l0⟩,rfl⟩,⟨1,⟨r1.le,le_rfl⟩,ends.symm⟩⟩
  refine ⟨A,B,t,L,H,closedA,closedB,cover,meet.trans pair,connA,connB,
    sizeOutside,sizeBetween,?_,?_⟩
  · intro u hu
    obtain ⟨inD,outside⟩ := Finset.mem_filter.mp hu
    obtain ⟨z,corner,eq⟩ := (atCorner u).mp inD
    refine ⟨z,corner,eq,?_⟩
    intro hz
    have within := timeA hz
    rw [eq] at within
    exact outside.elim (fun h => h.not_ge within.1) (fun h => h.not_ge within.2)
  · intro u hu
    obtain ⟨inD,within⟩ := Finset.mem_filter.mp hu
    obtain ⟨z,corner,eq⟩ := (atCorner u).mp inD
    refine ⟨z,corner,eq,?_⟩
    intro hz
    have away := timeB hz
    rw [eq] at away
    exact away.elim (fun h => within.1.not_ge h.2) (fun h => within.2.not_ge h.1)

end Lax610153Proofs
