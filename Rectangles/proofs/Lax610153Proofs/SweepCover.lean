import Lax610153Proofs.SweptBands

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.TimeRanges Lax610153.Bands Lax610153.StripPrefixes Lax610153.BandRegions
open Lax610153.Shapes Lax610153.Sweeps Lax610153.Slices Lax610153.Pieces Lax610153.Patterns
open Lax610153.Versions Lax610153.Sectors Lax610153.Panels

private theorem clip_full {l r a b : ℝ} (lr : l ≤ r)
    (cover : Set.Ioo l r ⊆ Set.Ioo a b) : clip l r a = l ∧ clip l r b = r := by
  rcases lr.eq_or_lt with equal | lt
  · subst r
    exact ⟨max_eq_left (min_le_right _ _), max_eq_left (min_le_right _ _)⟩
  have left : a ≤ l := by
    by_contra! la
    obtain ⟨x, hx, hmin⟩ := exists_between (lt_min lt la)
    exact (cover ⟨hx, hmin.trans_le (min_le_left _ _)⟩).1.not_ge
      (hmin.trans_le (min_le_right _ _)).le
  have right : r ≤ b := by
    by_contra! br
    obtain ⟨x, hmax, hx⟩ := exists_between (max_lt lt br)
    exact (cover ⟨(le_max_left _ _).trans_lt hmax, hx⟩).2.not_ge
      ((le_max_right _ _).trans_lt hmax).le
  exact ⟨max_eq_left ((min_le_left _ _).trans left), by
    rw [clip, min_eq_right right, max_eq_right lr]⟩

private theorem flat_cut_nonempty {v : Bool} {l r b t x : ℝ} (lr : l < r)
    (hx : x ∈ Set.Ioo b t) : (crossCut v l r b t x).Nonempty := by
  obtain ⟨y, yl, yr⟩ := exists_between lr
  refine ⟨pair v y x, ?_⟩
  cases v <;> exact ⟨⟨yl, yr⟩, rfl, hx⟩

private theorem bent_cut_nonempty {o l r : Point} {d : Dir} (f : ℝ ≃o ℝ) (lr : l ≤ r)
    (pos : 0 < l.1 ∧ 0 < l.2) {t : ℝ}
    (active : t ∈ Set.Ioo l.1 r.1 ∨ f t ∈ Set.Ioo l.2 r.2) :
    (moving o d l r f t).Nonempty := by
  obtain ⟨_, bounds, _⟩ := window_properties lr f
  let w := window l r f t
  obtain ⟨h, eq⟩ := chart_homeo o d
  have preimage (z : Point) (hz : z ∈ cut l r w) : (moving o d l r f t).Nonempty := by
    refine ⟨h.symm z, ?_⟩
    change chart o d (h.symm z) ∈ cut l r w
    rwa [← eq, h.apply_symm_apply]
  rcases active with hx | hy
  · obtain ⟨y, hy₀, hyl⟩ := exists_between pos.2
    have wx : w.1 = t := by
      change max l.1 (min t r.1) = t
      rw [min_eq_left hx.2.le, max_eq_right hx.1.le]
    apply preimage (t,y)
    refine ⟨?_, Or.inl ⟨wx.symm, hy₀.le, hyl.le.trans (bounds t).1.2⟩⟩
    exact (open_band lr ⟨pos.1.le,pos.2.le⟩).mpr
      ⟨pos.1.trans hx.1, hy₀, hx.2, hyl.trans_le lr.2, Or.inl hx.1⟩
  · obtain ⟨x, hx₀, hxl⟩ := exists_between pos.1
    have wy : w.2 = f t := by
      change max l.2 (min (f t) r.2) = f t
      rw [min_eq_left hy.2.le, max_eq_right hy.1.le]
    apply preimage (x,f t)
    refine ⟨?_, Or.inr ⟨wy.symm, hx₀.le, hxl.le.trans (bounds t).1.1⟩⟩
    exact (open_band lr ⟨pos.1.le,pos.2.le⟩).mpr
      ⟨hx₀, pos.2.trans hy.1, hxl.trans_le lr.1, hy.2, Or.inr hy.1⟩

/-- If every cut outside the prescribed open time range is empty, the
closed slice for that range is the full motion region. -/
theorem part_full_of_tails {m : Motion} (valid : m.valid) {a b : ℝ}
    (tails : ∀ t ∉ Set.Ioo a b, m.cutAt t = ∅) : (m.part a b).region = m.region := by
  classical
  have inside {t : ℝ} (cut : (m.cutAt t).Nonempty) : t ∈ Set.Ioo a b := by
    by_contra outside
    exact cut.ne_empty (tails t outside)
  cases m with
  | flat v l r lo hi =>
    have cover : Set.Ioo lo hi ⊆ Set.Ioo a b := fun _ ht =>
      inside (flat_cut_nonempty valid.1 ht)
    obtain ⟨hl, hu⟩ := clip_full valid.2 cover
    rw [Motion.part, hl, hu]
  | bent o d l r f =>
    have pos : 0 < l.1 ∧ 0 < l.2 := ⟨valid.2.1, valid.2.2.1⟩
    have coverX : Set.Ioo l.1 r.1 ⊆ Set.Ioo a b := fun _ ht =>
      inside (bent_cut_nonempty f valid.1 pos (Or.inl ht))
    have coverY : Set.Ioo l.2 r.2 ⊆ Set.Ioo (f a) (f b) := by
      intro x hx
      have cut : (f (f.symm x)) ∈ Set.Ioo l.2 r.2 := by simpa using hx
      obtain ⟨hl, hu⟩ := inside (bent_cut_nonempty f valid.1 pos (Or.inr cut))
      have lower : f a < f (f.symm x) := f.strictMono hl
      have upper : f (f.symm x) < f b := f.strictMono hu
      rw [f.apply_symm_apply] at lower upper
      exact ⟨lower,upper⟩
    obtain ⟨lx, rx⟩ := clip_full valid.1.1 coverX
    obtain ⟨ly, ry⟩ := clip_full valid.1.2 coverY
    have left : window l r f a = l := Prod.ext lx ly
    have right : window l r f b = r := Prod.ext rx ry
    rw [Motion.part, left, right]

private theorem motion_region_dense {m : Motion} (valid : m.valid) :
    m.region ⊆ closure (interior m.region) := by
  obtain ⟨F, _, _, properBoxes, _, areaEq⟩ := motion_boxes valid
  intro p hp
  obtain ⟨R, hR, hpt⟩ := Set.mem_iUnion₂.mp (areaEq.symm ▸ hp)
  have size := properBoxes R hR
  have reg : closure (interior (boxSet R)) = boxSet R := by
    rw [boxSet, interior_prod_eq, closure_prod_eq, closure_interior_Icc size.1.ne,
      closure_interior_Icc size.2.ne]
  have sub : boxSet R ⊆ m.region :=
    fun _ h => areaEq ▸ Set.mem_iUnion₂.mpr ⟨R, hR, h⟩
  exact closure_mono (interior_mono sub) (reg.symm ▸ hpt)

private theorem disjoint_motion_interiors {B : Cell} {A : Source B} {C D : Set Cell}
    (hc : C ∈ A.U) (hd : D ∈ A.U) {a b c d : ℝ} (ab : a ≤ b) (cd : c ≤ d)
    (apart : C = D → Disjoint (Set.Ioo a b) (Set.Ioo c d)) :
    Disjoint (interior ((A.m C).part a b).region) (interior ((A.m D).part c d).region) := by
  by_cases same : C = D
  · have sep := apart same
    subst D
    rcases ab.eq_or_lt with eq | ab
    · simp [eq, part_self]
    rcases cd.eq_or_lt with eq | cd
    · simp [eq, part_self]
    by_cases bc : b ≤ c
    · exact part_apart (A.valid C hc) ab.le bc cd.le
    by_cases da : d ≤ a
    · exact (part_apart (A.valid C hc) cd.le da ab.le).symm
    have mid : max a c < min b d :=
      lt_min (max_lt ab (lt_of_not_ge bc)) (max_lt (lt_of_not_ge da) cd)
    obtain ⟨t, hleft, hright⟩ := exists_between mid
    exact (Set.disjoint_left.mp sep
      ⟨(le_max_left _ _).trans_lt hleft, hright.trans_le (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans_lt hleft, hright.trans_le (min_le_right _ _)⟩).elim
  · have subC := (part_valid (A.valid C hc) ab).2
    have subD := (part_valid (A.valid D hd) cd).2
    rw [A.region C hc] at subC
    rw [A.region D hd] at subD
    exact (A.apart hc hd same).mono (interior_mono subC) (interior_mono subD)

/-- Disjoint sets of projected times give disjoint swept interiors. An
interior also misses the entire other closed sweep, including its boundary. -/
theorem sweep_apart_projected {B : Cell} (A : Source B) {f g : Tick → Prop}
    (apart : ∀ C ∈ A.U, ∀ t : ℝ, (∃ d, f ((C,t),d)) → (∃ d, g ((C,t),d)) → False) :
    Disjoint (interior (sweep A f)) (sweep A g) := by
  apply Set.disjoint_left.mpr
  rintro p pf ⟨D, hd, c, d, cd, gRead, pg⟩
  let T := ((A.m D).part c d).region
  have inner : Disjoint (interior T) (sweep A f) := by
    apply Set.disjoint_left.mpr
    rintro x xT ⟨C, hc, a, b, ab, fRead, xC⟩
    have sep := disjoint_motion_interiors hc hd ab cd (fun eq => by
      subst C
      exact Set.disjoint_left.mpr (fun t ht ht' => apart D hd t (fRead t ht) (gRead t ht')))
    have dense := motion_region_dense (part_valid (A.valid C hc) ab).1
    exact Set.disjoint_left.mp (sep.symm.closure_right isOpen_interior) xT (dense xC)
  have sep := (inner.mono_right interior_subset).symm.closure_right isOpen_interior
  have dense := motion_region_dense (part_valid (A.valid D hd) cd).1
  exact Set.disjoint_left.mp sep pf (dense pg)

theorem interval_copy_independent {f : Tick → Prop} {n : ℕ} (rows : intervals f n)
    {a b : Tick} (same : a.1 = b.1) : f a ↔ f b := by
  obtain ⟨W, _, _, _, eq⟩ := rows
  rw [eq a, eq b, same]

/-- Whole strips represented by interval rows forget the copy,
so disjointness on ticks already gives projected disjointness. -/
theorem sweep_apart {B : Cell} (A : Source B) {f g : Tick → Prop} {n k : ℕ}
    (fRows : intervals f n) (gRows : intervals g k) (apart : ∀ x, f x → g x → False) :
    Disjoint (interior (sweep A f)) (sweep A g) := by
  apply sweep_apart_projected A
  rintro C _ t ⟨q,hq⟩ ⟨z,hz⟩
  have copy {h : Tick → Prop} {n : ℕ} (hr : intervals h n) (d : Bool) :
      h ((C,t),d) → h ((C,t),true) :=
    (interval_copy_independent hr (a := ((C,t),d)) (b := ((C,t),true)) rfl).mp
  exact apart ((C,t),true) (copy fRows q hq) (copy gRows z hz)

/-- A finite family of whole strips that covers the states sweeps
the closed frame, including the outer boundary and all slice ends. -/
theorem sweep_cover {B : Cell} {A : Source B} {m s : ℕ} (r : Record A m s)
    {ι : Type} (W : Set ι) (fin : W.Finite) (f : ι → Tick → Prop)
    (valid : ∀ i ∈ W, ∀ x, f i x → x ∈ states r)
    (rows : ∀ i ∈ W, ∃ n, intervals (f i) n)
    (cover : ∀ x ∈ states r, ∃ i ∈ W, f i x) :
    (⋃ i ∈ W, sweep A (f i)) = boxSet B := by
  refine Set.Subset.antisymm ?_ ?_
  · intro p hp
    obtain ⟨i,hi,C,hc,a,b,ab,_,mem⟩ := Set.mem_iUnion₂.mp hp
    have sub := (part_valid (A.valid C hc) ab).2
    rw [A.region C hc] at sub
    exact A.inside C hc (sub mem)
  · classical
    intro p hp
    obtain ⟨C,hc,hp⟩ := A.cover p hp
    have hMotion : ((A.m C).part (r.R.lo C) (r.R.hi C)).region = area C :=
      (part_full_of_tails (A.valid C hc) (r.range.tails C hc)).trans (A.region C hc)
    have repr (i : ι) (hi : i ∈ W) :
        ∃ F : Set (Set Tick), F.Finite ∧ (∀ I ∈ F, Band I) ∧
          ∀ a, f i a ↔ ∃ I ∈ F, ∃ x ∈ I, x.1 = a.1 := by
      obtain ⟨_,F,hF,_,rest⟩ := rows i hi
      exact ⟨F,hF,rest⟩
    choose! F fFinite bands eq using repr
    have bounds (i) (hi : i ∈ W) (I) (hI : I ∈ F i) :=
      band_bounds r (bands i hi I hI) (fun x hx =>
        valid i hi x ((eq i hi x).mpr ⟨I,hI,x,hx,rfl⟩))
    let H := {I ∈ ⋃ i ∈ W, F i | panel I = C}
    have hFinite : H.Finite := (fin.biUnion fFinite).sep _
    have localCover (t : ℝ) (ht : t ∈ Set.Ioo (r.R.lo C) (r.R.hi C)) :
        ∃ I ∈ H, t ∈ Set.Icc (lower I) (upper I) := by
      obtain ⟨i,hi,mem⟩ := cover ((C,t),true) ⟨hc,ht.1.le,ht.2.le⟩
      obtain ⟨I,hI,x,hx,he⟩ := (eq i hi _).mp mem
      obtain ⟨host,range⟩ := (bounds i hi I hI).2.2.1 x hx
      have et : time x = t := congrArg Prod.snd he
      exact ⟨I,⟨Set.mem_iUnion₂.mpr ⟨i,hi,hI⟩,host.symm.trans (congrArg Prod.fst he)⟩, et ▸ range⟩
    have sub := part_covered (A.valid C hc) H hFinite lower upper (r.range.range C hc).le localCover
    obtain ⟨I,⟨hI,host⟩,mem⟩ := Set.mem_iUnion₂.mp (sub (hMotion.symm ▸ hp))
    obtain ⟨i,hi,idx⟩ := Set.mem_iUnion₂.mp hI
    obtain ⟨_,identity⟩ := sweep_eq r (valid i hi) (fFinite i hi) (bands i hi) (eq i hi)
    refine Set.mem_iUnion₂.mpr ⟨i,hi,?_⟩
    rw [identity]
    exact Set.mem_iUnion₂.mpr ⟨I,idx,host.symm ▸ mem⟩

/-- The whole-strip sweeps partition the original frame up to shared boundaries. -/
theorem sweep_partition {B : Cell} {A : Source B} {m s : ℕ} (r : Record A m s)
    {ι : Type} (W : Set ι) (fin : W.Finite) (f : ι → Tick → Prop)
    (valid : ∀ i ∈ W, ∀ x, f i x → x ∈ states r)
    (rows : ∀ i ∈ W, ∃ n, intervals (f i) n)
    (cov : ∀ x ∈ states r, ∃! i, i ∈ W ∧ f i x) :
    (⋃ i ∈ W, sweep A (f i)) = boxSet B ∧
      W.PairwiseDisjoint (fun i => interior (sweep A (f i))) := by
  refine ⟨sweep_cover r W fin f valid rows (fun x hx => (cov x hx).exists), ?_⟩
  intro i hi j hj ne
  obtain ⟨n,fi⟩ := rows i hi
  obtain ⟨k,fj⟩ := rows j hj
  have apart (x : Tick) (xi : f i x) (xj : f j x) : False :=
    ne ((cov x (valid i hi x xi)).unique ⟨hi,xi⟩ ⟨hj,xj⟩)
  exact (sweep_apart A fi fj apart).mono_right interior_subset

end Lax610153Proofs
