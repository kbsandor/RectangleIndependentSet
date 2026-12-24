import Lax610153.SegmentDissection
import Lax610153Proofs.SegmentBoxes
import Lax610153Proofs.Rays

/-! At the start of §4.1, extend both ends within disjoint neighborhoods.
Only the two moving coordinates need to avoid a finite set. -/
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Extensions
open Lax610153.Regions Lax610153.Lines Lax610153.SegmentDissection
open scoped Classical

private def ends (t : Segment) : Set ℝ := {t.lo, t.hi}

private theorem extend_inside {s : Segment} {H : Box ℝ}
    (room : points s ⊆ interior (boxSet H)) {D : Set ℝ} (fin : D.Finite) :
    ∃ t : Segment, onLine s t ∧ points s ⊆ points t ∧ points t ⊆ boxSet H ∧
      Disjoint (ends t) D := by
  let I := if s.vertical then H.y else H.x
  have a := room ((along_mem (s := s)).mpr (show s.lo ∈ Set.Icc s.lo s.hi from ⟨le_rfl,s.length_pos.le⟩))
  have b := room ((along_mem (s := s)).mpr (show s.hi ∈ Set.Icc s.lo s.hi from ⟨s.length_pos.le,le_rfl⟩))
  rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc] at a b
  have left : I.lo < s.lo := by
    cases h : s.vertical
    · simpa [I,along,h] using a.1.1
    · simpa [I,along,h] using a.2.1
  have right : s.hi < I.hi := by
    cases h : s.vertical
    · simpa [I,along,h] using b.1.2
    · simpa [I,along,h] using b.2.2
  obtain ⟨l,hl,nl⟩ := (Set.Ioo_infinite left).exists_notMem_finite fin
  obtain ⟨r,hr,nr⟩ := (Set.Ioo_infinite right).exists_notMem_finite fin
  let t : Segment := ⟨s.vertical,l,r,s.level,hl.2.trans (s.length_pos.trans hr.1)⟩
  refine ⟨t,⟨rfl,rfl⟩,?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := on_rod hp
    exact (along_mem (s := t)).mpr ⟨hl.2.le.trans hx.1,hx.2.trans hr.1.le⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := on_rod hp
    have h : x ∈ Set.Icc I.lo I.hi := ⟨hl.1.le.trans hx.1,hx.2.trans hr.2.le⟩
    cases hv : s.vertical
    · refine ⟨by simpa [I,along,t,hv] using h, ?_⟩
      simpa [along,t,hv] using Set.Ioo_subset_Icc_self a.2
    · refine ⟨?_,by simpa [I,along,t,hv] using h⟩
      simpa [along,t,hv] using Set.Ioo_subset_Icc_self a.1
  · exact Set.disjoint_left.mpr fun x hx => by
      rcases (show x = l ∨ x = r from hx) with rfl | rfl
      · exact nl
      · exact nr

variable {ι : Type} {S : ι → Segment} {V : Finset ι} {B : Box ℝ}

private theorem choose_extensions (H : ι → Box ℝ) (A : Finset ι)
    (room : ∀ i ∈ A, points (S i) ⊆ interior (boxSet (H i)))
    {D : Set ℝ} (fin : D.Finite) :
    ∃ T : ι → Segment, (∀ i ∈ A, onLine (S i) (T i) ∧ points (S i) ⊆ points (T i) ∧
        points (T i) ⊆ boxSet (H i) ∧ Disjoint (ends (T i)) D) ∧
      (A : Set ι).PairwiseDisjoint (fun i => ends (T i)) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨S,by simp,by simp⟩
  | @insert i A fresh ih =>
    obtain ⟨T,ok,apart⟩ := ih fun j hj => room j (Finset.mem_insert_of_mem hj)
    have finite : (D ∪ ⋃ j ∈ A, ends (T j)).Finite :=
      fin.union (A.finite_toSet.biUnion fun j _ => (Set.finite_singleton (T j).hi).insert (T j).lo)
    obtain ⟨t,same,sub,inside,safe⟩ := extend_inside (room i (Finset.mem_insert_self ..)) finite
    let U := Function.update T i t
    have eq (j : ι) (hj : j ∈ A) : U j = T j :=
      Function.update_of_ne (show j ≠ i from fun h => fresh (h ▸ hj)) _ _
    refine ⟨U,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [show U j = t from Function.update_self ..]
        exact ⟨same,sub,inside,safe.mono_right Set.subset_union_left⟩
      · rw [eq j hj]
        exact ok j hj
    · rw [Finset.coe_insert,Set.pairwiseDisjoint_insert_of_notMem (show i ∉ (A : Set ι) from fresh)]
      constructor
      · intro j hj k hk ne
        change Disjoint (ends (U j)) (ends (U k))
        rw [eq j hj,eq k hk]
        exact apart hj hk ne
      · intro j hj
        rw [show U i = t from Function.update_self ..,eq j hj]
        exact safe.mono_right ((Set.subset_iUnion₂ (s := fun k _ => ends (T k)) j hj).trans
          Set.subset_union_right)

private theorem distinct_projection {s t : Segment}
    (support : ¬onLine s t) (apart : Disjoint (ends s) (ends t))
    (left : t.level ∉ ends s) (right : s.level ∉ ends t) :
    Disjoint (heights s) (heights t) ∧ Disjoint (heights (turn s)) (heights (turn t)) := by
  cases a : s.vertical <;> cases b : t.vertical <;>
    simp only [onLine,a,b,heights,turn,Bool.not_true,Bool.not_false,if_true,
      Bool.false_eq_true,if_false,true_and] at *
  · exact ⟨Set.disjoint_singleton.mpr (Ne.symm support),apart⟩
  · exact ⟨Set.disjoint_singleton_left.mpr right,Set.disjoint_singleton_right.mpr left⟩
  · exact ⟨Set.disjoint_singleton_right.mpr left,Set.disjoint_singleton_left.mpr right⟩
  · exact ⟨apart,Set.disjoint_singleton.mpr (Ne.symm support)⟩

/-- The original segments remain subsets of their extensions. Neither
the frame nor the supporting lines move. -/
theorem extend_endpoints (h : Input S V B) :
    ∃ T : ι → Segment, Free T V B ∧ ∀ i ∈ V, points (S i) ⊆ points (T i) := by
  obtain ⟨H,room,disj⟩ := segment_boxes_of_disjoint h.separate (fun _ => openBox B)
    (fun _ _ => isOpen_Ioo.prod isOpen_Ioo) h.inside
  obtain ⟨T,ok,apart⟩ := choose_extensions H V (fun i hi => (room i hi).2.1)
    (V.finite_toSet.image fun i => (S i).level)
  have away (i j : ι) (hi : i ∈ V) (hj : j ∈ V) : (T j).level ∉ ends (T i) :=
    fun mem => Set.disjoint_left.mp (ok i hi).2.2.2 mem ⟨j,hj,(ok j hj).1.2.symm⟩
  have distinct (i j : ι) (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j) :=
    distinct_projection (s := T i) (t := T j)
      (fun same => h.supports hi hj ne
        ⟨(ok j hj).1.1.symm.trans (same.1.trans (ok i hi).1.1),
         (ok j hj).1.2.symm.trans (same.2.trans (ok i hi).1.2)⟩)
      (apart hi hj ne) (away i j hi hj) (away j i hj hi)
  refine ⟨T,⟨fun i hi => (ok i hi).2.2.1.trans (room i hi).2.2,
    fun i hi j hj ne => (disj hi hj ne).mono (ok i hi).2.2.1 (ok j hj).2.2.1,
    fun i hi j hj ne => (distinct i j hi hj ne).1,
    fun i hi j hj ne => (distinct i j hi hj ne).2⟩,fun i hi => (ok i hi).2.1⟩

end Lax610153Proofs
