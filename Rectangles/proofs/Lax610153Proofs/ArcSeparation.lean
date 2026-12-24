import Lax610153.BoundaryTime
import Lax610153Proofs.SplitNetwork
import Mathlib.Topology.Order.Compact

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.BoundaryTime

/-- Two marked times separating two points in circular order separate
those points on the frontier as well. -/
theorem arc_separation {P : Region} {γ : ℝ → Point}
    (cont : ContinuousOn γ (Set.Icc 0 1)) (ends : γ 0 = γ 1)
    (inj : Set.InjOn γ (Set.Ico 0 1)) (image : γ '' Set.Icc 0 1 = frontier P)
    {a b u v : ℝ} (ha : a ∈ Set.Ico 0 1) (hb : b ∈ Set.Ico 0 1)
    (hu : u ∈ Set.Ico 0 1) (hv : v ∈ Set.Ico 0 1)
    (order : a < u ∧ u < b) (other : v < a ∨ b < v)
    {L : Region} (conn : IsPreconnected L) (sub : L ⊆ frontier P)
    (first : γ a ∈ L) (last : γ b ∈ L) : γ u ∈ L ∨ γ v ∈ L := by
  let l := min u v
  let r := max u v
  let middle : Set ℝ := Set.Icc l r
  let outer : Set ℝ := Set.Icc 0 l ∪ Set.Icc r 1
  let A := γ '' middle
  let B := γ '' outer
  have l0 : 0 ≤ l := le_min hu.1 hv.1
  have r1 : r < 1 := max_lt hu.2 hv.2
  have l_r : l ≤ r := min_le_max
  have middleSub : middle ⊆ Set.Icc 0 1 :=
    fun _ ht => ⟨l0.trans ht.1, ht.2.trans r1.le⟩
  have outerSub : outer ⊆ Set.Icc 0 1 := by
    rintro t (ht | ht)
    · exact ⟨ht.1, ht.2.trans (l_r.trans r1.le)⟩
    · exact ⟨(l0.trans l_r).trans ht.1, ht.2⟩
  have closedA : IsClosed A :=
    (isCompact_Icc.image_of_continuousOn (cont.mono middleSub)).isClosed
  have closedB : IsClosed B :=
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (cont.mono outerSub)).isClosed
  have cover : L ⊆ A ∪ B := by
    intro z hz
    have rim := sub hz
    rw [← image] at rim
    obtain ⟨t,ht,rfl⟩ := rim
    by_cases hl : t ≤ l
    · exact Or.inr ⟨t,Or.inl ⟨ht.1,hl⟩,rfl⟩
    · by_cases hr : r ≤ t
      · exact Or.inr ⟨t,Or.inr ⟨hr,ht.2⟩,rfl⟩
      · exact Or.inl ⟨t,⟨le_of_not_ge hl,le_of_not_ge hr⟩,rfl⟩
  have touches : (L ∩ A).Nonempty ∧ (L ∩ B).Nonempty := by
    rcases other with vu | uv
    · have vu' : v ≤ u := (vu.trans order.1).le
      have midA : a ∈ middle := by
        change min u v ≤ a ∧ a ≤ max u v
        rw [min_eq_right vu',max_eq_left vu']
        exact ⟨vu.le,order.1.le⟩
      have outB : b ∈ outer := by
        refine Or.inr ⟨?_,hb.2.le⟩
        change max u v ≤ b
        rw [max_eq_left vu']
        exact order.2.le
      exact ⟨⟨γ a,first,⟨a,midA,rfl⟩⟩,⟨γ b,last,⟨b,outB,rfl⟩⟩⟩
    · have uv' : u ≤ v := (order.2.trans uv).le
      have midB : b ∈ middle := by
        change min u v ≤ b ∧ b ≤ max u v
        rw [min_eq_left uv',max_eq_right uv']
        exact ⟨order.2.le,uv.le⟩
      have outA : a ∈ outer := by
        refine Or.inl ⟨ha.1,?_⟩
        change a ≤ min u v
        rw [min_eq_left uv']
        exact order.1.le
      exact ⟨⟨γ b,last,⟨b,midB,rfl⟩⟩,⟨γ a,first,⟨a,outA,rfl⟩⟩⟩
  obtain ⟨z,hz,inA,inB⟩ := isPreconnected_closed_iff.mp conn A B closedA closedB cover touches.1 touches.2
  obtain ⟨s,hs,rfl⟩ := inA
  obtain ⟨t,ht,equal⟩ := inB
  have hs' : s ∈ Set.Ico 0 1 := ⟨l0.trans hs.1,hs.2.trans_lt r1⟩
  have isMarked : s = l ∨ s = r := by
    rcases (outerSub ht).2.lt_or_eq with under | lastTime
    · have same := inj ⟨(outerSub ht).1,under⟩ hs' equal
      subst t
      rcases ht with left | right
      · exact Or.inl (le_antisymm left.2 hs.1)
      · exact Or.inr (le_antisymm hs.2 right.1)
    · have zero : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
      have eqZero : γ 0 = γ s := ends.trans (lastTime ▸ equal)
      have timeZero := inj zero hs' eqZero
      exact Or.inl (le_antisymm (timeZero ▸ l0) hs.1)
  rcases le_total u v with uv | vu
  · rcases isMarked with atL | atR
    · exact Or.inl ((atL.trans (min_eq_left uv)) ▸ hz)
    · exact Or.inr ((atR.trans (max_eq_right uv)) ▸ hz)
  · rcases isMarked with atL | atR
    · exact Or.inr ((atL.trans (min_eq_right vu)) ▸ hz)
    · exact Or.inl ((atR.trans (max_eq_left vu)) ▸ hz)

private theorem horizontal_only_nodes {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p z : Site} (h : node f g z ∈ Set.uIcc (node f g p) (node f g (east p))) :
    z = p ∨ z = east p := by
  rw [horizontal_edge_eq hf] at h
  have y : z.2 = p.2 := hg.injective (Set.mem_singleton_iff.mp h.2)
  have lo : p.1 ≤ z.1 := hf.le_iff_le.mp h.1.1
  have hi : z.1 ≤ p.1+1 := hf.le_iff_le.mp h.1.2
  by_cases x : z.1 = p.1
  · exact Or.inl (Prod.ext x y)
  · exact Or.inr (Prod.ext (show z.1 = p.1+1 by omega) y)

private theorem vertical_only_nodes {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p z : Site} (h : node f g z ∈ Set.uIcc (node f g p) (node f g (north p))) :
    z = p ∨ z = north p := by
  rw [vertical_edge_eq hg] at h
  have x : z.1 = p.1 := hf.injective (Set.mem_singleton_iff.mp h.1)
  have lo : p.2 ≤ z.2 := hg.le_iff_le.mp h.2.1
  have hi : z.2 ≤ p.2+1 := hg.le_iff_le.mp h.2.2
  by_cases y : z.2 = p.2
  · exact Or.inl (Prod.ext x y)
  · exact Or.inr (Prod.ext x (show z.2 = p.2+1 by omega))

/-- The only grid vertices on a closed unit edge are its endpoints. -/
theorem edge_only_nodes {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {x y z : Site} (e : edge W x y)
    (h : node f g z ∈ Set.uIcc (node f g x) (node f g y)) : z = x ∨ z = y := by
  rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact horizontal_only_nodes hf hg h
  · rw [Set.uIcc_comm] at h
    exact (horizontal_only_nodes hf hg h).symm
  · exact vertical_only_nodes hf hg h
  · rw [Set.uIcc_comm] at h
    exact (vertical_only_nodes hf hg h).symm

theorem edge_preconnected {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {x y : Site} (e : edge W x y) :
    IsPreconnected (Set.uIcc (node f g x) (node f g y)) := by
  rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · rw [horizontal_edge_eq hf]
    exact isPreconnected_Icc.prod isPreconnected_singleton
  · rw [Set.uIcc_comm, horizontal_edge_eq hf]
    exact isPreconnected_Icc.prod isPreconnected_singleton
  · rw [vertical_edge_eq hg]
    exact isPreconnected_singleton.prod isPreconnected_Icc
  · rw [Set.uIcc_comm, vertical_edge_eq hg]
    exact isPreconnected_singleton.prod isPreconnected_Icc

/-- At least one of the two arcs between a boundary edge's endpoints
has no other boundary grid vertex. -/
theorem edge_time_gap {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {γ : ℝ → Point}
    (cont : ContinuousOn γ (Set.Icc 0 1)) (ends : γ 0 = γ 1)
    (inj : Set.InjOn γ (Set.Ico 0 1)) (image : γ '' Set.Icc 0 1 = frontier (mosaic f g W))
    (τ : Site → ℝ)
    (located : ∀ x, (∃ y, edge W x y) → τ x ∈ Set.Ico 0 1 ∧ γ (τ x) = node f g x)
    {x y : Site} (hxy : edge W x y) (lt : τ x < τ y) :
    gap (times W τ) (τ x) (τ y) := by
  classical
  by_cases inner : ∃ u, times W τ u ∧ (τ x < u ∧ u < τ y)
  · right
    intro v hv outside
    obtain ⟨u,hu,order⟩ := inner
    obtain ⟨p,hp,rfl⟩ := hu
    obtain ⟨q,hq,rfl⟩ := hv
    have atX := located x ⟨y,hxy⟩
    have atY := located y ⟨x,edge_swap W x y hxy⟩
    have atP := located p hp
    have atQ := located q hq
    have start : γ (τ x) ∈ Set.uIcc (node f g x) (node f g y) := by
      rw [atX.2]
      exact Set.left_mem_uIcc
    have stop : γ (τ y) ∈ Set.uIcc (node f g x) (node f g y) := by
      rw [atY.2]
      exact Set.right_mem_uIcc
    rcases arc_separation cont ends inj image atX.1 atY.1 atP.1 atQ.1 order outside
        (edge_preconnected hf hg hxy) (edge_frontier hf hg hxy) start stop with inP | inQ
    · rw [atP.2] at inP
      rcases edge_only_nodes hf hg hxy inP with rfl | rfl
      · exact (lt_irrefl _ order.1).elim
      · exact (lt_irrefl _ order.2).elim
    · rw [atQ.2] at inQ
      rcases edge_only_nodes hf hg hxy inQ with rfl | rfl <;> rcases outside with before | after
      · exact lt_irrefl _ before
      · exact (not_lt_of_gt lt) after
      · exact (not_lt_of_gt lt) before
      · exact lt_irrefl _ after
  · exact Or.inl (fun u hu order => inner ⟨u,hu,order⟩)

end Lax610153Proofs
