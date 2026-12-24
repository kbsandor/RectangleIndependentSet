import Lax610153Proofs.SweptPrefixes

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Groups Lax610153.Arms Lax610153.Patterns
open Lax610153.Sweeps Lax610153.Shapes Lax610153.BandRegions
open Lax610153.TimeRanges Lax610153.Predecessor Lax610153.Bands Lax610153.StripPrefixes
open Lax610153.Versions (Record)

private theorem corridor_coords (R : Cell) (v : Bool) :
    boxSet R = slab v (normalAxis R v).lo (normalAxis R v).hi
      (normalAxis R (!v)).lo (normalAxis R (!v)).hi := by
  ext p
  cases v
  · exact and_comm
  · rfl

/-- The open-at-base arms fit in closed rectangular corridors.
Their common transverse width gives a neighborhood even at the base. -/
theorem paired_boxes {j : Rod} {x : ℝ} {R S : Cell}
    (hx : x ∈ Set.Ioo j.bar.lo j.bar.hi)
    (up : arm ⟨j,true⟩ x ⊆ interior (boxSet R))
    (down : arm ⟨j,false⟩ x ⊆ interior (boxSet S)) :
    points j.bar ⊆ interior (boxSet R ∪ boxSet S) := by
  let v := !j.bar.vertical
  have first (t : ℝ) : coord (along j.bar t) v = t := by
    cases h : j.bar.vertical <;> simp [v,coord,along,h]
  have second (t : ℝ) : coord (along j.bar t) (!v) = j.bar.level := by
    cases h : j.bar.vertical <;> simp [v,coord,along,h]
  rw [corridor_coords R v,interior_slab] at up
  rw [corridor_coords S v,interior_slab] at down
  have upper (t : ℝ) (h : t ∈ Set.Ioc x j.bar.hi) :
      t ∈ Set.Ioo (normalAxis R v).lo (normalAxis R v).hi ∧
      j.bar.level ∈ Set.Ioo (normalAxis R (!v)).lo (normalAxis R (!v)).hi := by
    have e := up ⟨t,h,rfl⟩
    simp only [Set.mem_ofPred_eq, first, second] at e
    exact e
  have lower (t : ℝ) (h : t ∈ Set.Ico j.bar.lo x) :
      t ∈ Set.Ioo (normalAxis S v).lo (normalAxis S v).hi ∧
      j.bar.level ∈ Set.Ioo (normalAxis S (!v)).lo (normalAxis S (!v)).hi := by
    have e := down ⟨t,h,rfl⟩
    simp only [Set.mem_ofPred_eq, first, second] at e
    exact e
  have left : (normalAxis R v).lo ≤ x := by
    have sub : Set.Ioc x j.bar.hi ⊆ Set.Ici (normalAxis R v).lo :=
      fun t h => (upper t h).1.1.le
    have cl := closure_minimal sub isClosed_Ici
    rw [closure_Ioc hx.2.ne] at cl
    exact cl ⟨le_rfl,hx.2.le⟩
  have right : x ≤ (normalAxis S v).hi := by
    have sub : Set.Ico j.bar.lo x ⊆ Set.Iic (normalAxis S v).hi :=
      fun t h => (lower t h).1.2.le
    have cl := closure_minimal sub isClosed_Iic
    rw [closure_Ico hx.1.ne] at cl
    exact cl ⟨hx.1.le,le_rfl⟩
  let W := slab v (normalAxis S v).lo (normalAxis R v).hi
    (max (normalAxis S (!v)).lo (normalAxis R (!v)).lo)
    (min (normalAxis S (!v)).hi (normalAxis R (!v)).hi)
  have sub : W ⊆ boxSet R ∪ boxSet S := by
    rw [corridor_coords R v,corridor_coords S v]
    intro p h
    rcases le_total x (coord p v) with pos | neg
    · exact Or.inl ⟨⟨left.trans pos,h.1.2⟩,
        (le_max_right _ _).trans h.2.1,h.2.2.trans (min_le_right _ _)⟩
    · exact Or.inr ⟨⟨h.1.1,neg.trans right⟩,
        (le_max_left _ _).trans h.2.1,h.2.2.trans (min_le_left _ _)⟩
  apply Set.Subset.trans _ (interior_mono sub)
  unfold W
  rw [interior_slab]
  intro p hp
  obtain ⟨t,ht,rfl⟩ := on_rod hp
  simp only [Set.mem_ofPred_eq, first, second]
  have u := upper _ ⟨hx.2,le_rfl⟩
  have d := lower _ ⟨le_rfl,hx.1⟩
  exact ⟨⟨d.1.1.trans_le ht.1, ht.2.trans_lt u.1.2⟩,
    max_lt d.2.1 u.2.1, lt_min d.2.2 u.2.2⟩

variable {B : Cell} {A : Source B} {m s n : ℕ} {f : Tick → Prop}

/-- At most one carried tooth per endpoint in these schedules.
This includes endpoints at which two adjacent bands have the same cut. -/
theorem endpoint_teeth (A : Source B) {ends : Set (Set Cell × ℝ)} (fin : ends.Finite) :
    ∃ J : Set Rod, J.Finite ∧ J.ncard ≤ ends.ncard ∧
      ∀ C ∈ A.U, ∀ w ∈ carried A.M A.E C, (C,(A.m C).time w) ∈ ends → w.tip.rod ∈ J := by
  let hit := fun q : Set Cell × Stroke => (q.1,(A.m q.1).time q.2)
  let H := {q : Set Cell × Stroke | q.1 ∈ A.U ∧ q.2 ∈ carried A.M A.E q.1 ∧ hit q ∈ ends}
  have sub : Set.MapsTo hit H ends := fun _ h => h.2.2
  have inj : Set.InjOn hit H := by
    rintro ⟨C,w⟩ hw ⟨D,u⟩ hu eq
    have same : C = D := congrArg Prod.fst eq
    subst D
    exact Prod.ext rfl ((A.timed.schedule C hw.1).distinct hw.2.1 hu.2.1 (congrArg Prod.snd eq))
  have finite : H.Finite := fin.of_injOn sub inj
  let tooth := fun q : Set Cell × Stroke => q.2.tip.rod
  exact ⟨tooth '' H,finite.image _,(Set.ncard_image_le finite).trans
    (Set.ncard_le_ncard_of_injOn hit sub inj fin),
    fun C hc w hw e => ⟨(C,w),⟨hc,hw,e⟩,rfl⟩⟩

private theorem entered_box {C : Set Cell} {w : Stroke}
    (hc : C ∈ A.U) (hw : w ∈ carried A.M A.E C)
    (enters : ∃ l u, (A.m C).time w ∈ Set.Ioo l u ∧ ∀ t ∈ Set.Ioo l u, ∃ d, f ((C,t),d)) :
    ∃ x R, AtBase A.M w.tip.rod x ∧ x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi ∧
      boxSet R ⊆ sweep A f ∧ arm w.tip x ⊆ interior (boxSet R) := by
  obtain ⟨e,ne,x,bx,sup⟩ := hw
  obtain ⟨l,u,mid,cover⟩ := enters
  have le := (mid.1.trans mid.2).le
  have hx := arm_base_inside A.plan e ne bx
  have held := part_fits (A.valid C hc) hx (A.fits C hc w e ne x bx sup) mid
  obtain ⟨R,_,sub,carry⟩ := motion_corridor ((part_valid (A.valid C hc) le).1)
    (v := sideOf w) ⟨w,x,held,rfl⟩
  exact ⟨x,R,bx,hx,fun _ hp => ⟨C,hc,l,u,le,cover,sub hp⟩,carry _ _ held rfl⟩

/-- For an arbitrary finite collection of swept time bands, remove at
most twice the band count in assigned rods. Whenever both arm times
enter, the whole remaining rod is strictly inside, including its base. -/
theorem entered_segments (r : Record A m s) (state : ∀ x, f x → x ∈ states r)
    (rows : intervals f n) :
    ∃ J : Set Rod, J.Finite ∧ J.ncard ≤ 2*n ∧
      ∀ j ∉ J, ∀ C ∈ A.U, ∀ D ∈ A.U, ∀ w ∈ carried A.M A.E C,
        ∀ u ∈ carried A.M A.E D, w.tip = ⟨j,true⟩ → u.tip = ⟨j,false⟩ →
          (∃ d, f ((C,(A.m C).time w),d)) → (∃ d, f ((D,(A.m D).time u),d)) →
          points j.bar ⊆ interior (sweep A f) := by
  obtain ⟨W,fin,size,bands,eq⟩ := rows
  let left (I : Set Tick) := (panel I,lower I)
  let right (I : Set Tick) := (panel I,upper I)
  obtain ⟨J,finite,count,charge⟩ := endpoint_teeth A ((fin.image left).union (fin.image right))
  refine ⟨J,finite,count.trans ?_,?_⟩
  · rw [two_mul]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add ((Set.ncard_image_le fin).trans size) ((Set.ncard_image_le fin).trans size))
  have enters (C : Set Cell) (hc : C ∈ A.U) (w : Stroke) (hw : w ∈ carried A.M A.E C)
      (away : w.tip.rod ∉ J) (entry : ∃ d, f ((C,(A.m C).time w),d)) :
      ∃ l u, (A.m C).time w ∈ Set.Ioo l u ∧ ∀ t ∈ Set.Ioo l u, ∃ d, f ((C,t),d) := by
    obtain ⟨d,hd⟩ := entry
    obtain ⟨I,hI,y,hy,e⟩ := (eq _).mp hd
    have sub : I ⊆ states r := fun a ha => state a ((eq a).mpr ⟨I,hI,a,ha,rfl⟩)
    obtain ⟨_,_,each,inner⟩ := band_bounds r (bands _ hI) sub
    have host : panel I = C := (each y hy).1.symm.trans (congrArg Prod.fst e)
    have timeEq : time y = (A.m C).time w := congrArg Prod.snd e
    have t := (each y hy).2
    rw [timeEq] at t
    have ex := mt (charge C hc w hw) away
    refine ⟨lower I,upper I,⟨lt_of_le_of_ne t.1 (fun h => ex (Or.inl ⟨I,hI,Prod.ext host h⟩)),
      lt_of_le_of_ne t.2 (fun h => ex (Or.inr ⟨I,hI,Prod.ext host h.symm⟩))⟩,?_⟩
    intro z hz
    obtain ⟨a,ha,et⟩ := inner hz
    exact ⟨a.2,(eq _).mpr ⟨I,hI,a,ha,Prod.ext ((each a ha).1.trans host) et⟩⟩
  intro j away C hc D hd w hw u hu tw tu ew eu
  obtain ⟨x,R,bx,hx,subR,up⟩ :=
    entered_box hc hw (enters C hc w hw (by simpa only [tw] using away) ew)
  obtain ⟨y,S,by',_,subS,down⟩ :=
    entered_box hd hu (enters D hd u hu (by simpa only [tu] using away) eu)
  have rod : j ∈ A.D \ A.M := by
    simpa only [tw] using (show w.tip.rod ∈ A.D \ A.M from ⟨in_plan A.plan hw.1,hw.2.1⟩)
  rw [tw] at bx hx up
  rw [tu] at by' down
  have same : x = y := along_injective j.bar
    ((base_unique A.plan.diagram A.plan.spines rod).unique bx by')
  subst y
  exact (paired_boxes (j := j) hx up down).trans (interior_mono (Set.union_subset subR subS))

open Lax610153.StripFamily Lax610153.PrefixOrder Lax610153.Required
open Lax610153.StripSchedule
open Lax610153.Versions (base)

/-- Choose the endpoint charges once for each prefix, before selecting
a represented rod. Each represented rod has a single strip reading.
At every entered prefix outside its charge, the entire rod lies inside. -/
theorem prefix_tooth {r : Record A m s} {X : Sheet m s}
    (hs : 0 < s) (present : presents r X) (v : Fin m) :
    ∃ bad : (ℝ → Tick → Prop) → ℝ → Set Rod,
      (∀ g z, (bad g z).Finite ∧ (bad g z).ncard ≤ 2*((s+1)*(base s)^m)) ∧
      ∀ j, represented A r.R (protectedPairs (X.layers v)) j →
        ∃ (g : ℝ → Tick → Prop) (i : Rod) (C D : Set Cell) (w u : Stroke),
          ((∃ p ∈ X.paths v, g = pathReading p) ∨ ∃ c ∈ (X.layers v).rings, g = reading c) ∧
          i ∈ A.M ∧ i.label = j.label ∧ C ∈ A.U ∧ D ∈ A.U ∧
          w ∈ carried A.M A.E C ∧ u ∈ carried A.M A.E D ∧
          w.tip = ⟨j,true⟩ ∧ u.tip = ⟨j,false⟩ ∧
          togetherAt g (eventCopy A r.R C i w) (eventCopy A r.R D i u) ∧
          ∀ z, g z (eventCopy A r.R C i w) → j ∉ bad g z →
            points j.bar ⊆ interior (sweep A (g z)) := by
  classical
  let k := (s+1)*(base s)^m
  let isStrip := fun g : ℝ → Tick → Prop =>
    (∃ p ∈ X.paths v, g = pathReading p) ∨ ∃ c ∈ (X.layers v).rings, g = reading c
  have band (g : ℝ → Tick → Prop) (z : ℝ) (strip : isStrip g) :
      (∀ a, g z a → a ∈ states r) ∧ intervals (g z) k := by
    have counts := strip_prefixes hs present v
    rcases strip with ⟨p,h,rfl⟩ | ⟨c,h,rfl⟩
    · refine ⟨?_,?_⟩
      · rintro a ⟨x,hx,_,i,hi,ex⟩
        have st := ((present.2 v).inside p h i hi ⟨x,hx,rfl⟩).1
        change a.1.1 ∈ A.U ∧ a.1.2 ∈ Set.Icc (r.R.lo a.1.1) (r.R.hi a.1.1)
        rw [← ex]
        exact st
      · obtain ⟨W,fin,le,rest⟩ := (counts.1 p h).2 z
        exact ⟨W,fin,le.trans ((counts.1 p h).1.trans (Nat.le_mul_of_pos_left _ (by omega))),rest⟩
    · refine ⟨?_,?_⟩
      · rintro a ⟨x,hx,i,hi,ex⟩
        have st := (present.1.1 v).cycles.inside _ h i hi x hx.1
        change a.1.1 ∈ A.U ∧ a.1.2 ∈ Set.Icc (r.R.lo a.1.1) (r.R.hi a.1.1)
        rw [← ex]
        exact st
      · obtain ⟨W,fin,le,rest⟩ := (counts.2 c h).2 z
        exact ⟨W,fin,le.trans (Nat.mul_le_mul_left _ (counts.2 c h).1),rest⟩
  have cost (g : ℝ → Tick → Prop) (z : ℝ) :
      ∃ J : Set Rod, J.Finite ∧ J.ncard ≤ 2*k ∧
      (isStrip g → ∀ j ∉ J, ∀ C ∈ A.U, ∀ D ∈ A.U, ∀ w ∈ carried A.M A.E C,
        ∀ u ∈ carried A.M A.E D, w.tip = ⟨j,true⟩ → u.tip = ⟨j,false⟩ →
          (∃ d, g z ((C,(A.m C).time w),d)) → (∃ d, g z ((D,(A.m D).time u),d)) →
          points j.bar ⊆ interior (sweep A (g z))) := by
    by_cases h : isStrip g
    · obtain ⟨J,fin,count,inc⟩ := entered_segments r (band g z h).1 (band g z h).2
      exact ⟨J,fin,count,fun _ => inc⟩
    · exact ⟨∅,Set.finite_empty,by simp,fun strip => (h strip).elim⟩
  choose bad fin bound inc using cost
  refine ⟨bad,fun g z => ⟨fin g z,bound g z⟩,?_⟩
  intro j rep
  obtain ⟨i,hi,label,C,hc,D,hd,w,hw,u,hu,tw,tu,same⟩ := assigned_event present v rep
  have joint : ∃ g, isStrip g ∧ togetherAt g (eventCopy A r.R C i w) (eventCopy A r.R D i u) := by
    rcases same with ⟨p,hp,eq⟩ | ⟨c,hc',eq⟩
    · exact ⟨_,Or.inl ⟨p,hp,rfl⟩,eq⟩
    · exact ⟨_,Or.inr ⟨c,hc',rfl⟩,eq⟩
  obtain ⟨g,strip,sync⟩ := joint
  refine ⟨g,i,C,D,w,u,strip,hi,label,hc,hd,hw,hu,tw,tu,sync,?_⟩
  intro z entry away
  exact inc g z strip j away C hc D hd w hw u hu tw tu
    ⟨r.R.index (C,i),entry⟩ ⟨r.R.index (D,i),(sync.2 z).mp entry⟩

end Lax610153Proofs
