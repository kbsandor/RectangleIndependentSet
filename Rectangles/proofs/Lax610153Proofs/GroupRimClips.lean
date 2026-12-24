import Lax610153.GroupSweep
import Lax610153.Rim
import Lax610153Proofs.ClipTiles
import Lax610153Proofs.FreeBands

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.CellGrid Lax610153.Rim
open scoped Classical

/-- The closed components after regularly clipping a region to each group. -/
def groupClips (P : Region) (F : Finset Region) : Set Region :=
  {R | ∃ Q ∈ F, ∃ x ∈ interior P ∩ interior Q,
    R = component (closure (interior (P ∩ Q))) x}

theorem group_clip_geometry {P : Region} {F : Finset Region}
    (reg : IsRegion P) (shapes : ∀ Q ∈ F, IsRegion Q)
    (coverFrame : P ⊆ ⋃ Q ∈ F, Q) (apart : (F : Set Region).PairwiseDisjoint interior) :
    (groupClips P F).Finite ∧ (⋃ R ∈ groupClips P F, R) = P ∧
      (groupClips P F).PairwiseDisjoint interior ∧
      (∀ R ∈ groupClips P F, IsRegion R ∧ IsConnected (interior R)) := by
  let clip (Q : Region) := closure (interior (P ∩ Q))
  have clips (Q) (hq : Q ∈ F) := clip_region reg (shapes Q hq)
  have pieces (Q) (hq : Q ∈ F) := component_partition (clips Q hq)
  choose! D mem cover disj shape using pieces
  have repr : groupClips P F = ⋃ Q ∈ F, (D Q : Set Region) := by
    ext R
    constructor
    · rintro ⟨Q,hQ,x,hx,rfl⟩
      refine Set.mem_iUnion₂.mpr ⟨Q,hQ,(mem Q hQ _).mpr ⟨x, ?_, rfl⟩⟩
      simpa only [clip, clip_interior reg (shapes Q hQ)] using hx
    · intro h
      obtain ⟨Q,hQ,hR⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨x,hx,hr⟩ := (mem Q hQ R).mp hR
      exact ⟨Q,hQ,x,by simpa only [clip, clip_interior reg (shapes Q hQ)] using hx,hr.symm⟩
  have fin : (groupClips P F).Finite := by
    rw [repr]
    exact F.finite_toSet.biUnion (fun Q _ => (D Q).finite_toSet)
  have all (R) (hr : R ∈ groupClips P F) : IsRegion R ∧ IsConnected (interior R) := by
    rw [repr] at hr
    obtain ⟨Q,hQ,hR⟩ := Set.mem_iUnion₂.mp hr
    obtain ⟨regR,ne,conn⟩ := shape Q hQ R hR
    exact ⟨regR,ne,conn⟩
  refine ⟨fin,Set.Subset.antisymm ?_ ?_,?_,all⟩
  · intro z hz
    obtain ⟨R,hr,hz⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨Q,hQ,x,_,rfl⟩ := hr
    exact closure_minimal (interior_subset.trans Set.inter_subset_left) (region_isClosed reg)
      (component_sub isClosed_closure x hz)
  · conv => lhs; rw [← region_closure_interior reg]
    apply closure_minimal _ (fin.isClosed_biUnion (fun R hr => region_isClosed (all R hr).1))
    intro z hz
    obtain ⟨Q,hQ,hzQ⟩ := Set.mem_iUnion₂.mp (coverFrame (interior_subset hz))
    have hclip : z ∈ clip Q := by
      rw [← region_closure_interior (shapes Q hQ)] at hzQ
      unfold clip
      rw [interior_inter]
      exact isOpen_interior.inter_closure ⟨hz,hzQ⟩
    change z ∈ closure (interior (P ∩ Q)) at hclip
    rw [← cover Q hQ] at hclip
    obtain ⟨R,hR,hzR⟩ := Set.mem_iUnion₂.mp hclip
    exact Set.mem_iUnion₂.mpr ⟨R, repr.symm ▸ Set.mem_iUnion₂.mpr ⟨Q,hQ,hR⟩,hzR⟩
  · intro R hR T hT ne
    obtain ⟨Q,hQ,x,_,rfl⟩ := hR
    obtain ⟨A,hA,y,_,rfl⟩ := hT
    change Disjoint (interior (component (closure (interior (P ∩ Q))) x))
      (interior (component (closure (interior (P ∩ A))) y))
    rw [component_open_part isClosed_closure _,
      component_open_part isClosed_closure _, clip_interior reg (shapes Q hQ),
      clip_interior reg (shapes A hA)]
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have same : Q = A := by
      by_contra de
      exact Set.disjoint_left.mp (apart hQ hA de)
        (connectedComponentIn_subset _ _ hz).2 (connectedComponentIn_subset _ _ hz').2
    subst A
    apply ne
    rw [component,component,clip_interior reg (shapes Q hQ)]
    exact (congrArg closure ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm))

theorem group_clip_segment {P Q : Region} {F : Finset Region} {e : Segment}
    (regP : IsRegion P) (regQ : IsRegion Q) (q : Q ∈ F)
    (insideP : points e ⊆ interior P) (insideQ : points e ⊆ interior Q) :
    ∃ R ∈ groupClips P F, points e ⊆ interior R := by
  obtain ⟨x,hx⟩ := segment_nonempty e
  have hx' : x ∈ interior P ∩ interior Q := ⟨insideP hx,insideQ hx⟩
  refine ⟨_, ⟨Q,q,x,hx',rfl⟩, ?_⟩
  rw [component_open_part isClosed_closure _,clip_interior regP regQ]
  exact (segment_connected e).subset_connectedComponentIn hx (fun z hz => ⟨insideP hz,insideQ hz⟩)

/-- A rim-free piece is a whole group, since a group has connected interior. -/
theorem group_clip_misses_eq {P R : Region} {F : Finset Region}
    (reg : IsRegion P) (shapes : ∀ Q ∈ F, IsRegion Q)
    (connected : ∀ Q ∈ F, IsConnected (interior Q))
    (hR : R ∈ misses P (groupClips P F)) : R ∈ F ∧ interior R ⊆ interior P := by
  obtain ⟨⟨Q,hQ,x,hx,rfl⟩,none⟩ := hR
  have no : ∀ e : Segment, ¬ points e ⊆
      frontier P ∩ closure (connectedComponentIn (interior P ∩ interior Q) x) := by
    simpa only [component,clip_interior reg (shapes Q hQ)] using none
  have openEq : connectedComponentIn (interior P ∩ interior Q) x = interior Q := by
    rw [clip_without_rim reg (shapes Q hQ) hx no]
    exact Set.Subset.antisymm (connectedComponentIn_subset _ _)
      ((connected Q hQ).2.subset_connectedComponentIn hx.2 Set.Subset.rfl)
  have id : component (closure (interior (P ∩ Q))) x = Q := by
    rw [component,clip_interior reg (shapes Q hQ),openEq,region_closure_interior (shapes Q hQ)]
  rw [id]
  exact ⟨hQ, openEq ▸ fun _ hz => (connectedComponentIn_subset _ _ hz).1⟩

theorem group_clip_misses_count {P : Region} {F : Finset Region} {M : Finset Point}
    (reg : IsRegion P) (shapes : ∀ Q ∈ F, IsRegion Q)
    (connected : ∀ Q ∈ F, IsConnected (interior Q))
    (apart : (F : Set Region).PairwiseDisjoint interior)
    (marks : ∀ Q ∈ F, ∃ x ∈ M, x ∈ interior Q) :
    (misses P (groupClips P F)).ncard ≤ (M.filter (· ∈ interior P)).card := by
  let U := misses P (groupClips P F)
  have mark (R) (hR : R ∈ U) : ∃ x ∈ M.filter (· ∈ interior P), x ∈ interior R := by
    obtain ⟨hF,sub⟩ := group_clip_misses_eq reg shapes connected hR
    obtain ⟨x,hx,inside⟩ := marks R hF
    exact ⟨x, Finset.mem_filter.mpr ⟨hx,sub inside⟩,inside⟩
  choose! f hM hR using mark
  have inj : Set.InjOn f U := by
    intro R h₁ T h₂ eq
    by_contra different
    exact Set.disjoint_left.mp (apart (group_clip_misses_eq reg shapes connected h₁).1
      (group_clip_misses_eq reg shapes connected h₂).1 different)
      (hR R h₁) (eq ▸ hR T h₂)
  simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard_of_injOn f hM inj
    (M.filter (· ∈ interior P)).finite_toSet

end Lax610153Proofs
