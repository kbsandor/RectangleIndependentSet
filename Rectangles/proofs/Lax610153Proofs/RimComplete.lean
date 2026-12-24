import Lax610153.Rim
import Lax610153Proofs.ComplementTiles
import Lax610153Proofs.RimGraph

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Spines Lax610153.Ranking Lax610153.Rim

/-- A finite union of closed boxes fits strictly inside a proper frame. -/
theorem region_enclosing_box {P : Region} (reg : IsRegion P) :
    ∃ B : Box ℝ, proper B ∧ P ⊆ interior (boxSet B) := by
  have compact : IsCompact P := by
    obtain ⟨n,boxes,_,rfl⟩ := reg
    exact isCompact_iUnion fun _ => isCompact_Icc.prod isCompact_Icc
  have projX := compact.image (continuous_fst : Continuous (Prod.fst : Point → ℝ))
  have projY := compact.image (continuous_snd : Continuous (Prod.snd : Point → ℝ))
  obtain ⟨xl,lowX⟩ := projX.bddBelow
  obtain ⟨xu,highX⟩ := projX.bddAbove
  obtain ⟨yl,lowY⟩ := projY.bddBelow
  obtain ⟨yu,highY⟩ := projY.bddAbove
  let B : Box ℝ := ⟨⟨min xl 0 - 1,max xu 0 + 1⟩,⟨min yl 0 - 1,max yu 0 + 1⟩⟩
  have lo_lt (a : ℝ) : min a 0 - 1 < 0 := by linarith [min_le_right a 0]
  have hi_lt (a : ℝ) : 0 < max a 0 + 1 := by linarith [le_max_right a 0]
  have size : proper B := ⟨(lo_lt xl).trans (hi_lt xu),(lo_lt yl).trans (hi_lt yu)⟩
  refine ⟨B,size,?_⟩
  rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
  intro p hp
  have x : p.1 ∈ Prod.fst '' P := Set.mem_image_of_mem _ hp
  have y : p.2 ∈ Prod.snd '' P := Set.mem_image_of_mem _ hp
  have lower {a z : ℝ} (h : a ≤ z) : min a 0 - 1 < z := by linarith [min_le_left a 0]
  have upper {a z : ℝ} (h : z ≤ a) : z < max a 0 + 1 := by linarith [le_max_left a 0]
  exact ⟨⟨lower (lowX x),upper (highX x)⟩,⟨lower (lowY y),upper (highY y)⟩⟩

private theorem frontier_in_complement {P : Region} {B : Box ℝ}
    (closed : IsClosed P) (inside : P ⊆ interior (boxSet B)) :
    frontier P ⊆ closure (boxSet B \ P) := by
  intro p hp
  rw [frontier_eq_closure_inter_closure, closed.closure_eq] at hp
  apply mem_closure_iff.mpr
  intro U hU hpu
  obtain ⟨q,hq,notP⟩ := mem_closure_iff.mp hp.2 _
    (hU.inter isOpen_interior) ⟨hpu,inside hp.1⟩
  exact ⟨q,hq.1,interior_subset hq.2,notP⟩

/-- Data of the completed rim tiling. The added tiles cover the closed
complement and transfer each segment contact on the old boundary to a
segment adjacency in the completed tiling. -/
structure CompleteRim (P : Region) (V : Finset Region) (B : Box ℝ) (A : Finset Region) : Prop where
  frame : proper B
  enclosed : P ⊆ interior (boxSet B)
  addedCount : A.card ≤ sides P + 8
  different : Disjoint A V
  addedCover : (⋃ Q ∈ A, Q) = closure (boxSet B \ P)
  cover : (⋃ T ∈ A ∪ V, T) = boxSet B
  apart : ((A ∪ V : Finset Region) : Set Region).PairwiseDisjoint interior
  regular : ∀ T ∈ A ∪ V, IsRegion T ∧ IsConnected (interior T)
  addedSides : ∀ Q ∈ A, sides Q ≤ 2*(sides P+8)+4
  contact : ∀ T ∈ V, ∀ e : Segment, points e ⊆ frontier P ∩ T →
    ∃ Q ∈ A, ∃ f : Segment, points f ⊆ points e ∩ (T ∩ Q)

theorem rim_complete_in_frame {P : Region} {B : Box ℝ} (reg : IsRegion P)
    (size : proper B) (inside : P ⊆ interior (boxSet B)) (V : Finset Region)
    (tiles : (⋃ T ∈ V, T) = P) (apart : (V : Set Region).PairwiseDisjoint interior)
    (tile : ∀ T ∈ V, IsRegion T ∧ IsConnected (interior T)) :
    ∃ A : Finset Region, CompleteRim P V B A := by
  classical
  let R := closure (boxSet B \ P)
  have frameSub := inside.trans interior_subset
  obtain ⟨A,_,coversA,apartA,count,tileA⟩ := complement_tiles reg frameSub size
  obtain ⟨full,separated⟩ := complement_cover frameSub size
  have boxA {a : Region} (ha : a ∈ A) : a ⊆ R := by
    intro p hp
    change p ∈ closure (boxSet B \ P)
    rw [← coversA]
    exact Set.mem_iUnion₂.mpr ⟨a,ha,hp⟩
  have boxV {t : Region} (ht : t ∈ V) : t ⊆ P :=
    fun _ hp => tiles ▸ Set.mem_iUnion₂.mpr ⟨t,ht,hp⟩
  have cross {a t : Region} (ha : a ∈ A) (ht : t ∈ V) :
      Disjoint (interior a) (interior t) :=
    separated.symm.mono (interior_mono (boxA ha)) (interior_mono (boxV ht))
  have different : Disjoint A V := by
    apply Finset.disjoint_left.mpr
    intro t hA hV
    obtain ⟨p,hp⟩ := (tileA t hA).2.1.nonempty
    exact Set.disjoint_left.mp (cross hA hV) hp hp
  refine ⟨A,size,inside,count,different,coversA,?_,?_,?_,fun Q hQ => (tileA Q hQ).2.2,?_⟩
  · rw [← full,← coversA,← tiles]
    ext p
    simp only [Set.mem_iUnion,Set.mem_union,Finset.mem_union]
    constructor
    · rintro ⟨T,ha | hv,hp⟩
      · exact Or.inr ⟨T,ha,hp⟩
      · exact Or.inl ⟨T,hv,hp⟩
    · rintro (⟨T,hv,hp⟩ | ⟨T,ha,hp⟩)
      · exact ⟨T,Or.inr hv,hp⟩
      · exact ⟨T,Or.inl ha,hp⟩
  · rw [Finset.coe_union]
    apply apartA.union apart
    intro a ha t ht _
    exact cross ha ht
  · intro T hT
    rcases Finset.mem_union.mp hT with ha | hv
    · exact ⟨(tileA T ha).1,(tileA T ha).2.1⟩
    · exact tile T hv
  · intro T _ e hit
    have carried : points e ⊆ ⋃ Q ∈ A, Q := by
      rw [coversA]
      exact fun p hp => frontier_in_complement (region_isClosed reg) inside (hit hp).1
    obtain ⟨Q,hQ,f,sub⟩ := cover_subsegment A (fun Q hQ => region_isClosed (tileA Q hQ).1) carried
    exact ⟨Q,hQ,f,fun p hp => ⟨(sub hp).1,(hit (sub hp).1).2,(sub hp).2⟩⟩

/-- Complete a finite tiling by regular components inside a strictly
larger proper box. -/
theorem rim_complete {P : Region} (reg : IsRegion P) (V : Finset Region)
    (tiles : (⋃ T ∈ V, T) = P) (apart : (V : Set Region).PairwiseDisjoint interior)
    (tile : ∀ T ∈ V, IsRegion T ∧ IsConnected (interior T)) :
    ∃ (B : Box ℝ) (A : Finset Region), CompleteRim P V B A := by
  obtain ⟨B,size,inside⟩ := region_enclosing_box reg
  obtain ⟨A,complete⟩ := rim_complete_in_frame reg size inside V tiles apart tile
  exact ⟨B,A,complete⟩

/-- Every original tile other than the tiles counted by `misses` is
adjacent through a positive-length segment to an added tile. -/
theorem rim_complete_dominates {P : Region} {V A : Finset Region} {B : Box ℝ}
    (complete : CompleteRim P V B A) {T : Region} (hT : T ∈ V)
    (touches : T ∉ misses P (V : Set Region)) :
    ∃ Q ∈ A, ∃ e : Segment, points e ⊆ T ∩ Q := by
  by_contra no
  apply touches
  refine ⟨hT,fun e he => ?_⟩
  obtain ⟨Q,hQ,f,sub⟩ := complete.contact T hT e he
  exact no ⟨Q,hQ,f,sub.trans Set.inter_subset_right⟩

end Lax610153Proofs
