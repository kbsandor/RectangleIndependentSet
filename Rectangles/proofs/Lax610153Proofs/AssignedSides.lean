import Lax610153Proofs.StripPartition

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.TimeRanges Lax610153.Bands Lax610153.StripFamily Lax610153.CyclicStrip
open Lax610153.Strips Lax610153.StripSchedule Lax610153.RowAccounting
open Lax610153.BandRegions Lax610153.StripPrefixes Lax610153.PrefixOrder
open Lax610153.Versions (Record base)
open Lax610153.WholeStrips
open scoped Classical
variable {B : Cell} {A : Source B} {m s n : ℕ} {r : Record A m s} {X : Sheet m s}
variable {v : Fin m} {i : Index s} {f g : Tick → Prop}

open Lax610153.Spines Lax610153.Arms Lax610153.Extensions Lax610153.Required Lax610153.Sweeps
open Lax610153.Panels Lax610153.Combs Lax610153.Provisional
variable {j : Rod} {C D : Set Cell} {w u : Stroke} {a b : Tick}

private theorem time_away (r : Record A m s) (state : ∀ x, f x → x ∈ states r)
    {W : Set (Set Tick)} (fin : W.Finite) (bands : ∀ I ∈ W, Band I)
    (eq : ∀ a, f a ↔ ∃ I ∈ W, ∃ x ∈ I, x.1 = a.1)
    (excluded : ∀ I ∈ W, panel I = a.1.1 → lower I ≠ time a ∧ upper I ≠ time a) :
    ∃ l u, time a ∈ Set.Ioo l u ∧ ∀ t ∈ Set.Ioo l u, ∀ d, (f ((a.1.1,t),d) ↔ f a) := by
  have valid (I : Set Tick) (hi : I ∈ W) : I ⊆ states r :=
    fun y hy => state y ((eq y).mpr ⟨I,hi,y,hy,rfl⟩)
  have information (I : Set Tick) (hi : I ∈ W) := band_bounds r (bands I hi) (valid I hi)
  have pos {x : Tick} (hx : f x) :
      ∃ I ∈ W, panel I = x.1.1 ∧ time x ∈ Set.Icc (lower I) (upper I) := by
    obtain ⟨I,hi,y,hy,e⟩ := (eq _).mp hx
    have p := (information _ hi).2.2.1 _ hy
    have t : time y = time x := congrArg Prod.snd e
    exact ⟨I,hi,p.1.symm.trans (congrArg Prod.fst e),t ▸ p.2⟩
  have inner (I : Set Tick) (hi : I ∈ W) (e : panel I = a.1.1)
      (t : ℝ) (ht : t ∈ Set.Ioo (lower I) (upper I)) (x : Tick)
      (same : x.1.1 = a.1.1) (stamp : time x = t) : f x := by
    obtain ⟨y,hy,et⟩ := (information _ hi).2.2.2 ht
    exact (eq x).mpr ⟨I,hi,y,hy,Prod.ext
      (((information _ hi).2.2.1 _ hy).1.trans (e.trans same.symm)) (et.trans stamp.symm)⟩
  have strict (I : Set Tick) (hi : I ∈ W) (e : panel I = a.1.1)
      (t : time a ∈ Set.Icc (lower I) (upper I)) : time a ∈ Set.Ioo (lower I) (upper I) :=
    ⟨lt_of_le_of_ne t.1 (excluded _ hi e).1,lt_of_le_of_ne t.2 (excluded _ hi e).2.symm⟩
  by_cases ha : f a
  · obtain ⟨I,hi,e,ht⟩ := pos ha
    exact ⟨_,_,strict I hi e ht,fun t h d => iff_of_true (inner _ hi e t h _ rfl rfl) ha⟩
  let V := {I ∈ W | panel I = a.1.1}
  have small : V.Finite := fin.subset fun _ hi => hi.1
  let bad := ⋃ I ∈ V, Set.Icc (lower I) (upper I)
  have closed : IsClosed bad := small.isClosed_biUnion (fun _ _ => isClosed_Icc)
  have outside : time a ∈ badᶜ := by
    intro hit
    obtain ⟨I,⟨hi,e⟩,ht⟩ := Set.mem_iUnion₂.mp hit
    exact ha (inner _ hi e _ (strict I hi e ht) a rfl rfl)
  obtain ⟨l,u,mid,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (closed.isOpen_compl.mem_nhds outside)
  refine ⟨l,u,mid,fun t ht d => iff_of_false ?_ ha⟩
  intro h
  obtain ⟨I,hi,e,hi'⟩ := pos h
  exact sub ht (Set.mem_iUnion₂.mpr ⟨I,⟨hi,e⟩,hi'⟩)

private theorem local_corridor (hc : C ∈ A.U) (hw : w ∈ carried A.M A.E C)
    (ha : a.1 = (C,(A.m C).time w))
    (nearby : ∃ l u, time a ∈ Set.Ioo l u ∧ ∀ t ∈ Set.Ioo l u, ∀ d, g ((a.1.1,t),d)) :
    ∃ x R, AtBase A.M w.tip.rod x ∧ x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi ∧
      boxSet R ⊆ sweep A g ∧ arm w.tip x ⊆ interior (boxSet R) := by
  obtain ⟨e,ne,x,bx,sup⟩ := hw
  obtain ⟨l,t,mid,cover⟩ := nearby
  have le := (mid.1.trans mid.2).le
  have hx := arm_base_inside A.plan e ne bx
  have same : time a = (A.m C).time w := congrArg Prod.snd ha
  rw [same] at mid
  have held := part_fits (A.valid C hc) hx (A.fits C hc w e ne x bx sup) mid
  obtain ⟨R,_,sub,hold⟩ := motion_corridor ((part_valid (A.valid C hc) le).1)
    (v := sideOf w) ⟨w,x,held,rfl⟩
  rw [ha] at cover
  exact ⟨x,R,bx,hx,fun _ hp => ⟨C,hc,l,t,le,fun z h => ⟨true,cover z h true⟩,sub hp⟩,
    hold _ _ held rfl⟩

/-- Charge both ends of each band, even when the neighboring band abuts it.
The same exceptional set works on both sides of the prefix. -/
theorem assigned_sides (r : Record A m s) (state : ∀ x, f x → x ∈ states r)
    (rep : intervals f n) :
    ∃ J : Finset Rod, J.card ≤ 2*n ∧
      ∀ j ∉ J, ∀ k ∈ A.M, ∀ C ∈ A.U, ∀ D ∈ A.U, ∀ w ∈ carried A.M A.E C,
        ∀ u ∈ carried A.M A.E D, w.tip = ⟨j,true⟩ → u.tip = ⟨j,false⟩ →
          (f (eventCopy A r.R C k w) ↔ f (eventCopy A r.R D k u)) →
          (f (eventCopy A r.R C k w) → points j.bar ⊆ interior (sweep A f)) ∧
          (¬ f (eventCopy A r.R C k w) → Disjoint (points j.bar) (sweep A f)) := by
  have independent := @interval_copy_independent f n rep
  obtain ⟨W,fin,size,bands,eq⟩ := rep
  let left (I : Set Tick) := (panel I,lower I)
  let right (I : Set Tick) := (panel I,upper I)
  obtain ⟨J,finite,count,charge⟩ := endpoint_teeth A ((fin.image left).union (fin.image right))
  refine ⟨finite.toFinset,?_,?_⟩
  · rw [← Set.ncard_eq_toFinset_card J finite, two_mul]
    exact count.trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add ((Set.ncard_image_le fin).trans size) ((Set.ncard_image_le fin).trans size)))
  intro j away k _ C hc D hd w hw u hu tw tu sync
  have out : j ∉ J := fun hj => away (finite.mem_toFinset.mpr hj)
  let a := eventCopy A r.R C k w
  let b := eventCopy A r.R D k u
  let test (x : Tick) := f x ↔ f a
  have near (K : Set Cell) (hK : K ∈ A.U) (z : Stroke) (hz : z ∈ carried A.M A.E K)
      (rod : z.tip.rod = j) (x : Tick) (pos : x.1 = (K,(A.m K).time z)) (same : test x) :
      ∃ l t, time x ∈ Set.Ioo l t ∧ ∀ y ∈ Set.Ioo l t, ∀ d, test ((x.1.1,y),d) := by
    have away' := mt (charge K hK z hz) (show z.tip.rod ∉ J by rw [rod]; exact out)
    have ex (I : Set Tick) (hi : I ∈ W) (e : panel I = x.1.1) :
        lower I ≠ time x ∧ upper I ≠ time x := by
      refine ⟨fun h => away' (Or.inl ⟨I,hi,(Prod.ext e h : left I = x.1).trans pos⟩),
        fun h => away' (Or.inr ⟨I,hi,(Prod.ext e h : right I = x.1).trans pos⟩)⟩
    obtain ⟨l,t,mid,nearby⟩ := time_away r state fin bands eq ex
    exact ⟨l,t,mid,fun y hy d => (nearby y hy d).trans same⟩
  obtain ⟨x,R,bx,hx,subR,up⟩ := local_corridor hc hw (a := a) rfl
    (near C hc w hw (by rw [tw]) a rfl Iff.rfl)
  obtain ⟨y,S,by',_,subS,down⟩ := local_corridor hd hu (a := b) rfl
    (near D hd u hu (by rw [tu]) b rfl sync.symm)
  have rod : j ∈ A.D \ A.M := by
    simpa only [tw] using (show w.tip.rod ∈ A.D \ A.M from ⟨in_plan A.plan hw.1,hw.2.1⟩)
  rw [tw] at bx hx up
  rw [tu] at by' down
  have same : x = y := along_injective j.bar
    ((base_unique A.plan.diagram A.plan.spines rod).unique bx by')
  subst y
  have contained : points j.bar ⊆ interior (sweep A test) :=
    (paired_boxes (j := j) hx up down).trans (interior_mono (Set.union_subset subR subS))
  refine ⟨fun yes => contained.trans (interior_mono (sweep_mono A (fun _ h => h.mpr yes))),?_⟩
  intro no
  refine Disjoint.mono_left contained (sweep_apart_projected A ?_)
  rintro K _ t ⟨d,iff⟩ ⟨c,h⟩
  exact no (iff.mp ((independent (a := ((K,t),c)) (b := ((K,t),d)) rfl).mp h))

end Lax610153Proofs
