import Lax610153.PlanarBags
import Lax610153Proofs.ClipSegment
import Lax610153Proofs.CorrectionCost
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Lax610153Proofs
open Lax610153.PlanarBags
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Spines Lax610153.Extensions Lax610153.Lines
open scoped Classical

private theorem tile_union_region (V : Finset Region) (h : ∀ T ∈ V, IsRegion T) :
    IsRegion (⋃ T ∈ V, T) := by
  induction V using Finset.induction_on with
  | empty =>
    refine ⟨0,Fin.elim0,fun i => Fin.elim0 i,?_⟩
    simp
  | @insert T V fresh ih =>
    rw [Finset.set_biUnion_insert]
    exact region_union (h T (Finset.mem_insert_self _ _))
      (ih fun R hR => h R (Finset.mem_insert_of_mem hR))

private theorem some_closed_member {ι : Type} {Y : Type} [TopologicalSpace Y]
    (V : Finset ι) (F : ι → Set Y) (closed : ∀ i ∈ V, IsClosed (F i))
    {U : Set Y} (op : IsOpen U) (ne : U.Nonempty) (cover : U ⊆ ⋃ i ∈ V, F i) :
    ∃ i ∈ V, (U ∩ interior (F i)).Nonempty := by
  induction V using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨p,hp⟩ := ne
    simpa using cover hp
  | @insert i V fresh ih =>
    have closeI := closed i (Finset.mem_insert_self _ _)
    by_cases sub : U ⊆ F i
    · obtain ⟨p,hp⟩ := ne
      exact ⟨i,Finset.mem_insert_self _ _,p,hp,interior_maximal sub op hp⟩
    · have ne' : (U \ F i).Nonempty := Set.not_subset.mp sub
      have cover' : U \ F i ⊆ ⋃ j ∈ V, F j := by
        intro p hp
        have inV := cover hp.1
        rw [Finset.set_biUnion_insert] at inV
        exact inV.resolve_left hp.2
      obtain ⟨j,hj,p,hp,hj'⟩ := ih (fun j hj => closed j (Finset.mem_insert_of_mem hj))
        (op.sdiff closeI) ne' cover'
      exact ⟨j,Finset.mem_insert_of_mem hj,p,hp.1,hj'⟩

/-- A finite closed cover of a positive segment has a member that
contains a positive subsegment. -/
theorem cover_subsegment (V : Finset Region) {s : Segment}
    (closed : ∀ T ∈ V, IsClosed T) (cover : points s ⊆ ⋃ T ∈ V, T) :
    ∃ T ∈ V, ∃ t : Segment, points t ⊆ points s ∩ T := by
  let F := fun T : Region => along s ⁻¹' T
  have cont : Continuous (along s) := by
    unfold along
    split <;> fun_prop
  let I := Set.Ioo s.lo s.hi
  have sub : I ⊆ ⋃ T ∈ V, F T := by
    intro x hx
    obtain ⟨T,hT,hit⟩ := Set.mem_iUnion₂.mp (cover (along_mem.mpr ⟨hx.1.le,hx.2.le⟩))
    exact Set.mem_iUnion₂.mpr ⟨T,hT,hit⟩
  obtain ⟨T,hT,p,hp⟩ := some_closed_member V F (fun T hT => (closed T hT).preimage cont)
    isOpen_Ioo (Set.nonempty_Ioo.mpr s.length_pos) sub
  obtain ⟨a,ha,around⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.inter isOpen_interior) p hp
  let t : Segment := ⟨s.vertical, p-a/2, p+a/2, s.level, by linarith⟩
  refine ⟨T,hT,t,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := on_rod hz
  have inBall : x ∈ Metric.ball p a := by
    rw [Real.ball_eq_Ioo]
    change x ∈ Set.Icc (p-a/2) (p+a/2) at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have here := around inBall
  change along s x ∈ points s ∩ T
  exact ⟨along_mem.mpr ⟨here.1.1.le,here.1.2.le⟩, show x ∈ F T from interior_subset here.2⟩

private theorem both_cover_segment {D E : Finset Region} {s : Segment}
    (dClosed : ∀ T ∈ D, IsClosed T) (eClosed : ∀ T ∈ E, IsClosed T)
    (dCover : points s ⊆ ⋃ T ∈ D, T) (eCover : points s ⊆ ⋃ T ∈ E, T) :
    ∃ T ∈ D, ∃ Q ∈ E, ∃ t : Segment, points t ⊆ T ∩ Q := by
  obtain ⟨T,hT,t,hSub⟩ := cover_subsegment D dClosed dCover
  obtain ⟨Q,hQ,w,hSub'⟩ := cover_subsegment E eClosed
    (fun _ hz => eCover (hSub hz).1)
  exact ⟨T,hT,Q,hQ,w,fun _ hz => ⟨(hSub (hSub' hz).1).2,(hSub' hz).2⟩⟩

private theorem cross_tile_groups {V D E : Finset Region} {B : Box ℝ}
    (dSub : D ⊆ V) (eSub : E ⊆ V)
    (distinct : Disjoint D E) (nd : D.Nonempty) (ne : E.Nonempty)
    (reg : ∀ T ∈ V, IsRegion T) (nonempty : ∀ T ∈ V, (interior T).Nonempty)
    (apart : (V : Set Region).PairwiseDisjoint interior)
    (cover : (⋃ T ∈ D, T) ∪ (⋃ T ∈ E, T) = boxSet B) :
    ∃ T ∈ D, ∃ Q ∈ E, ∃ t : Segment, points t ⊆ T ∩ Q := by
  let P := ⋃ T ∈ D, T
  let Q := ⋃ T ∈ E, T
  let H := interior (boxSet B)
  have pReg : IsRegion P := tile_union_region D (fun T ht => reg T (dSub ht))
  have pClosed := region_isClosed pReg
  have qClosed : IsClosed Q :=
    isClosed_biUnion_finset fun T ht => region_isClosed (reg T (eSub ht))
  have conn : IsPreconnected H := by
    dsimp [H]
    rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
    exact isPreconnected_Ioo.prod isPreconnected_Ioo
  have frame : H ⊆ P ∪ Q := fun _ h => cover.symm ▸ interior_subset h
  have hitP : (H ∩ P).Nonempty := by
    obtain ⟨T,hT⟩ := nd
    obtain ⟨x,hx⟩ := nonempty T (dSub hT)
    have sub : T ⊆ P := fun _ hz => Set.mem_iUnion₂.mpr ⟨T,hT,hz⟩
    exact ⟨x, interior_mono (sub.trans fun _ hz => cover ▸ Or.inl hz) hx, sub (interior_subset hx)⟩
  have hitQ : (H ∩ Q).Nonempty := by
    obtain ⟨T,hT⟩ := ne
    obtain ⟨x,hx⟩ := nonempty T (eSub hT)
    have sub : T ⊆ Q := fun _ hz => Set.mem_iUnion₂.mpr ⟨T,hT,hz⟩
    exact ⟨x, interior_mono (sub.trans fun _ hz => cover ▸ Or.inr hz) hx, sub (interior_subset hx)⟩
  obtain ⟨p,hp,pP,pQ⟩ := isPreconnected_closed_iff.mp conn P Q pClosed qClosed frame hitP hitQ
  have qOut : Disjoint Q (interior P) := by
    apply Set.disjoint_left.mpr
    intro z zq zp
    obtain ⟨T,hT,zT⟩ := Set.mem_iUnion₂.mp zq
    have tOut : Disjoint P (interior T) := by
      apply Set.disjoint_left.mpr
      intro y yp yt
      obtain ⟨R,hR,yR⟩ := Set.mem_iUnion₂.mp yp
      have diff : R ≠ T := by
        intro eq
        exact Finset.disjoint_left.mp distinct hR (eq.symm ▸ hT)
      have sep := (apart (dSub hR) (eSub hT) diff).closure_left isOpen_interior
      exact Set.disjoint_left.mp sep ((region_closure_interior (reg R (dSub hR))).symm ▸ yR) yt
    have sep := (tOut.mono_left interior_subset).symm.closure_left isOpen_interior
    exact Set.disjoint_left.mp sep ((region_closure_interior (reg T (eSub hT))).symm ▸ zT) zp
  have front : p ∈ frontier P := ⟨subset_closure pP, Set.disjoint_left.mp qOut pQ⟩
  obtain ⟨s,seg⟩ := region_frontier_segment pReg isOpen_interior front hp
  have left : points s ⊆ P := fun _ hz => pClosed.closure_eq ▸ (seg hz).1.1
  have right : points s ⊆ Q := by
    intro z hz
    obtain ⟨rim,inH⟩ := seg hz
    by_contra out
    have sub : H \ Q ⊆ P := fun _ hw => (frame hw.1).resolve_right hw.2
    exact rim.2 (interior_maximal sub (isOpen_interior.sdiff qClosed) ⟨inH,out⟩)
  exact both_cover_segment (fun T ht => region_isClosed (reg T (dSub ht)))
    (fun T ht => region_isClosed (reg T (eSub ht))) left right

/-- A finite frame tiling by regular regions is connected through
positive-length contacts, including when several tiles meet at a point. -/
theorem tile_graph_connected (V : Finset Region) {B : Box ℝ} (sz : proper B)
    (reg : ∀ T ∈ V, IsRegion T) (nonempty : ∀ T ∈ V, (interior T).Nonempty)
    (cover : (⋃ T ∈ V, T) = boxSet B) (apart : (V : Set Region).PairwiseDisjoint interior) :
    (tileGraph V).Connected := by
  obtain ⟨x,hx⟩ := box_open_nonempty sz
  have inV := interior_subset hx
  rw [← cover] at inV
  obtain ⟨T,hT,xT⟩ := Set.mem_iUnion₂.mp inV
  let a : ↥V := ⟨T,hT⟩
  refine ((tileGraph V).connected_iff_exists_forall_reachable).mpr ⟨a,?_⟩
  intro b
  by_contra no
  let W := V.attach.filter (fun w => (tileGraph V).Reachable a w)
  let D : Finset Region := W.image Subtype.val
  let E := V \ D
  have memD (v : ↥V) : v.val ∈ D ↔ (tileGraph V).Reachable a v := by
    constructor
    · intro hv
      obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hv
      have same : j = v := Subtype.ext eq
      exact same ▸ (Finset.mem_filter.mp hj).2
    · intro hv
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hv⟩,rfl⟩
  have dSub : D ⊆ V := fun _ h => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact i.property
  have eSub : E ⊆ V := Finset.sdiff_subset
  have diff : Disjoint D E := Finset.disjoint_left.mpr
    fun _ hd he => (Finset.mem_sdiff.mp he).2 hd
  have all : (⋃ T ∈ D, T) ∪ (⋃ T ∈ E, T) = boxSet B := by
    rw [← cover]
    ext z
    constructor
    · rintro (hz | hz)
      · obtain ⟨T,ht,hz⟩ := Set.mem_iUnion₂.mp hz
        exact Set.mem_iUnion₂.mpr ⟨T,dSub ht,hz⟩
      · obtain ⟨T,ht,hz⟩ := Set.mem_iUnion₂.mp hz
        exact Set.mem_iUnion₂.mpr ⟨T,eSub ht,hz⟩
    · intro hz
      obtain ⟨T,ht,hz⟩ := Set.mem_iUnion₂.mp hz
      by_cases hd : T ∈ D
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨T,hd,hz⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨T,Finset.mem_sdiff.mpr ⟨ht,hd⟩,hz⟩)
  have dn : D.Nonempty := ⟨T,(memD a).mpr SimpleGraph.Reachable.rfl⟩
  have en : E.Nonempty := ⟨b.val,Finset.mem_sdiff.mpr ⟨b.property, fun hb => no ((memD b).mp hb)⟩⟩
  obtain ⟨U,hu,Q,hq,e,hit⟩ := cross_tile_groups dSub eSub diff dn en reg nonempty apart all
  let u : ↥V := ⟨U,dSub hu⟩
  let q : ↥V := ⟨Q,eSub hq⟩
  have neq : u ≠ q := by
    intro eq
    have same : U = Q := congrArg Subtype.val eq
    exact Finset.disjoint_left.mp diff hu (same.symm ▸ hq)
  have adj : (tileGraph V).Adj u q := ⟨neq,e,hit⟩
  have reachable := ((memD u).mp hu).trans adj.reachable
  exact (Finset.mem_sdiff.mp hq).2 ((memD q).mpr reachable)

end Lax610153Proofs
