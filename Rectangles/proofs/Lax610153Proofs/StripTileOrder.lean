import Lax610153Proofs.StripTileSweep

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid Lax610153.Panels
open Lax610153.Predecessor Lax610153.Groups Lax610153.StripSchedule Lax610153.WholeStrips
open Lax610153.Versions (Record)
open scoped Classical

/-- Tiles completed before the active one in the chosen finite order. -/
noncomputable def groupBefore {U : Finset Region} (ord : ↥U ≃ Fin U.card) (a : ↥U) : Finset Region :=
  (U.attach.filter (fun b => ord b < ord a)).image Subtype.val

theorem groupBefore_subset {U : Finset Region} (ord : ↥U ≃ Fin U.card) (a : ↥U) :
    groupBefore ord a ⊆ U := by
  intro Z hZ
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hZ
  exact b.2

theorem groupBefore_active {U : Finset Region} (ord : ↥U ≃ Fin U.card) (a : ↥U) :
    a.1 ∉ groupBefore ord a := by
  intro h
  obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp h
  have same : b = a := Subtype.ext eq
  subst b
  exact (lt_irrefl _) (Finset.mem_filter.mp hb).2

theorem groupBefore_succ_card {U : Finset Region} (ord : ↥U ≃ Fin U.card) (a : ↥U) :
    (insert a.1 (groupBefore ord a)).card ≤ U.card :=
  Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨a.2,groupBefore_subset ord a⟩)

theorem groupBefore_mono {U : Finset Region} (ord : ↥U ≃ Fin U.card) {a b : ↥U}
    (h : ord a ≤ ord b) : groupBefore ord a ⊆ groupBefore ord b := by
  intro Z hZ
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hZ
  obtain ⟨hc, less⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,less.trans_le h⟩,rfl⟩

private theorem group_before_active_mem {U : Finset Region} (ord : ↥U ≃ Fin U.card) {a b : ↥U}
    (h : ord a < ord b) : a.1 ∈ groupBefore ord b :=
  Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,h⟩,rfl⟩

private theorem strip_group_prefix_mono {W W' : Finset Region} {T P P' : Region}
    (earlier : W ⊆ W') (contained : P ⊆ P') :
    stripGroupPrefix W T P ⊆ stripGroupPrefix W' T P' := by
  intro p hp
  rcases (show p ∈ (⋃ Z ∈ W, Z) ∪ closure (interior T ∩ interior P) from hp) with hit | hit
  · obtain ⟨Z,hZ,hp⟩ := Set.mem_iUnion₂.mp hit
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨Z,earlier hZ,hp⟩)
  · exact Or.inr (closure_mono (Set.inter_subset_inter_right _ (interior_mono contained)) hit)

private theorem strip_group_prefix_advance {U : Finset Region} (ord : ↥U ≃ Fin U.card)
    {a b : ↥U} (before : ord a < ord b) (closed : IsClosed a.1) (P P' : Region) :
    stripGroupPrefix (groupBefore ord a) a.1 P ⊆ stripGroupPrefix (groupBefore ord b) b.1 P' := by
  intro p hp
  rcases (show p ∈ (⋃ Z ∈ groupBefore ord a, Z) ∪
      closure (interior a.1 ∩ interior P) from hp) with hit | hit
  · obtain ⟨Z,hZ,hp⟩ := Set.mem_iUnion₂.mp hit
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨Z,groupBefore_mono ord before.le hZ,hp⟩)
  · have sub : closure (interior a.1 ∩ interior P) ⊆ a.1 :=
      closure_minimal (Set.inter_subset_left.trans interior_subset) closed
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨a.1,group_before_active_mem ord before,sub hit⟩)

variable {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s} {X : Sheet m s} {v : Fin m}

/-- The actual prefixes on any chosen order of a group form a nested
family. Every generic interior mark belongs to its active tile and
appears on one of those prefixes. -/
theorem strip_group_ordered_events (hs : 0 < s) (h : presents r X)
    {V U : Finset Region} (sub : U ⊆ V) (ord : ↥U ≃ Fin U.card)
    (origin : ∀ T, T ∈ V ↔
      ∃ i ∈ members X v, ∃ x ∈ interior (zone A i), component (zone A i) x = T)
    (reg : ∀ T ∈ V, IsRegion T) (apart : (V : Set Region).PairwiseDisjoint interior) :
    ∃ i : ↥U → Index s,
      (∀ a, i a ∈ members X v ∧
        ∃ x ∈ interior (zone A (i a)), component (zone A (i a)) x = a.1) ∧
      (∀ a b : ↥U, ∀ t u : ℝ,
        stripGroupPrefix (groupBefore ord a) a.1 (portion A (i a) t) ⊆
          stripGroupPrefix (groupBefore ord b) b.1 (portion A (i b) u) ∨
        stripGroupPrefix (groupBefore ord b) b.1 (portion A (i b) u) ⊆
          stripGroupPrefix (groupBefore ord a) a.1 (portion A (i a) t)) ∧
      ∃ Z : Set ℝ, Z.Countable ∧ ∀ p ∈ interior (⋃ T ∈ U, T), p.1 ∉ Z → p.2 ∉ Z →
        ∃ a : ↥U, ∃ t : ℝ, p ∈ interior a.1 ∧
          p ∈ frontier (stripGroupPrefix (groupBefore ord a) a.1 (portion A (i a) t)) := by
  choose i actual using fun a : ↥U => (origin a.1).mp (sub a.2)
  have inStrip (a : ↥U) : a.1 ⊆ zone A (i a) := by
    obtain ⟨hi,x,_,eq⟩ := actual a
    rw [← eq]
    exact component_sub (region_isClosed
      (sweep_complexity r (whole_state h hi) (whole_intervals h hi)).1) x
  obtain ⟨cover, stripApart⟩ := whole_partition h v
  refine ⟨i,actual,?_,?_⟩
  · intro a b t u
    rcases lt_trichotomy (ord a) (ord b) with before | same | after
    · exact Or.inl (strip_group_prefix_advance ord before (region_isClosed (reg _ (sub a.2))) _ _)
    · obtain rfl := ord.injective same
      exact ((whole_geometry hs h (actual a).1).2.2.1 t u).imp
        (strip_group_prefix_mono (fun _ hx => hx)) (strip_group_prefix_mono (fun _ hx => hx))
    · exact Or.inr (strip_group_prefix_advance ord after (region_isClosed (reg _ (sub b.2))) _ _)
  obtain ⟨Z,count,mark⟩ := mark_events hs h v
  have groupFrame : (⋃ T ∈ U, T) ⊆ boxSet B := by
    rw [← cover]
    intro p hp
    obtain ⟨T,hT,loc⟩ := Set.mem_iUnion₂.mp hp
    exact Set.mem_iUnion₂.mpr ⟨i ⟨T,hT⟩,(actual ⟨T,hT⟩).1,inStrip ⟨T,hT⟩ loc⟩
  refine ⟨Z,count,?_⟩
  intro p hp hx hy
  obtain ⟨j,hj,inJ,t,event⟩ := mark p (interior_mono groupFrame hp) hx hy
  let T := component (zone A j) p
  have hT : T ∈ V := (origin T).mpr ⟨j,hj,p,inJ,rfl⟩
  have zClosed : IsClosed (zone A j) := region_isClosed
    (sweep_complexity r (whole_state h hj) (whole_intervals h hj)).1
  have inT : p ∈ interior T := by
    unfold T
    rw [component_open_part zClosed]
    exact mem_connectedComponentIn inJ
  obtain ⟨R,hR,hitR⟩ := Set.mem_iUnion₂.mp (interior_subset hp)
  have sameTile : T = R := by
    by_contra neq
    have dis := (apart hT (sub hR) neq).closure_right isOpen_interior
    rw [region_closure_interior (reg R (sub hR))] at dis
    exact Set.disjoint_left.mp dis inT hitR
  subst R
  let a : ↥U := ⟨T,hR⟩
  have sameStrip : i a = j := by
    by_contra neq
    exact Set.disjoint_left.mp (stripApart (actual a).1 hj neq)
      (interior_mono (inStrip a) inT) inJ
  refine ⟨a,t,inT,?_⟩
  rw [sameStrip]
  have hP : IsRegion (portion A j t) :=
    (sweep_complexity r (prefix_state h hj t) ((strip_intervals hs h hj).2 t)).1
  exact strip_group_prefix_event ((groupBefore_subset ord a).trans sub) hT
    (groupBefore_active ord a) reg apart hP inT event

end Lax610153Proofs
