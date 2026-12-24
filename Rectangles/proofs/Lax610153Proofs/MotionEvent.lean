import Lax610153Proofs.MotionParts
import Lax610153Proofs.FitCuts

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Sectors Lax610153.Shapes
open Lax610153.Patterns Lax610153.Sweeps Lax610153.Slices Lax610153.Pieces

private theorem flat_point_event {v : Bool} {l r b t : ℝ} {p : Point}
    (hp : p ∈ interior (Motion.flat v l r b t).region) :
    let m := Motion.flat v l r b t
    let z := coord p (!v)
    p ∈ m.cutAt z ∧ ∀ a c, a ≤ c →
      (p ∈ (m.part a c).region → a ≤ z ∧ z ≤ c) ∧
      (a < z ∧ z < c → p ∈ interior (m.part a c).region) ∧
      (a < z ∧ c = z ∨ a = z ∧ z < c → p ∈ frontier (m.part a c).region) := by
  intro m z
  change p ∈ interior (if b < t then slab v l r b t else ∅) at hp
  have active : b < t := by
    by_contra! inactive
    simp [not_lt_of_ge inactive] at hp
  rw [if_pos active, interior_slab] at hp
  have hz : z ∈ Set.Ioo b t := hp.2
  have before (x : ℝ) : clip b t x < z ↔ x < z := (clamp_cross hz).1
  have after (x : ℝ) : z < clip b t x ↔ z < x := (clamp_cross hz).2.1
  have lower (x : ℝ) : clip b t x ≤ z ↔ x ≤ z := by
    simpa only [not_lt] using not_congr (after x)
  have upper (x : ℝ) : z ≤ clip b t x ↔ z ≤ x := by
    simpa only [not_lt] using not_congr (before x)
  have eq (x : ℝ) : clip b t x = z ↔ x = z := (clamp_cross hz).2.2
  refine ⟨⟨hp.1,rfl,hz⟩, ?_⟩
  intro a c _
  let R := (m.part a c).region
  refine ⟨?_,?_,?_⟩
  · intro mem
    change p ∈ (if clip b t a < clip b t c then slab v l r (clip b t a) (clip b t c) else ∅) at mem
    split at mem
    · exact ⟨(lower a).mp mem.2.1, (upper c).mp mem.2.2⟩
    · exact mem.elim
  · rintro ⟨early,late⟩
    have left := (before a).mpr early
    have right := (after c).mpr late
    change p ∈ interior (if clip b t a < clip b t c then slab v l r (clip b t a) (clip b t c) else ∅)
    rw [if_pos (left.trans right), interior_slab]
    exact ⟨hp.1,left,right⟩
  · intro edge
    have bounds : clip b t a ≤ z ∧ z ≤ clip b t c := by
      rcases edge with ⟨ha,hc⟩ | ⟨ha,hc⟩
      · exact ⟨(before a).mpr ha |>.le, ((eq c).mpr hc).ge⟩
      · exact ⟨((eq a).mpr ha).le, (after c).mpr hc |>.le⟩
    have grows : clip b t a < clip b t c := by
      rcases edge with ⟨ha,_⟩ | ⟨_,hc⟩
      · exact ((before a).mpr ha).trans_le bounds.2
      · exact bounds.1.trans_lt ((after c).mpr hc)
    have slabEq : R = slab v l r (clip b t a) (clip b t c) := by
      change (if clip b t a < clip b t c then _ else _) = _
      rw [if_pos grows]
    have here : p ∈ R := by
      rw [slabEq]
      exact ⟨Set.Ioo_subset_Icc_self hp.1,bounds⟩
    refine ⟨subset_closure here, ?_⟩
    intro inside
    change p ∈ interior R at inside
    rw [slabEq, interior_slab] at inside
    rcases edge with ⟨_,hc⟩ | ⟨ha,_⟩
    · exact ((after c).mp inside.2.2).ne hc.symm
    · exact ((before a).mp inside.2.1).ne ha

private theorem clip_threshold {l r z : ℝ} (zr : z < r) (different : z ≠ l) (t : ℝ) :
    (z ≤ clip l r t ↔ (l < z → z ≤ t)) ∧
    (z < clip l r t ↔ (l < z → z < t)) := by
  by_cases h : l < z
  · have clamp := clamp_cross (show z ∈ Set.Ioo l r from ⟨h,zr⟩) (y := t)
    have after := not_congr clamp.1
    simp only [not_lt] at after
    simpa only [h,true_implies,clip] using And.intro after clamp.2.1
  · have lower : z < l := lt_of_le_of_ne (le_of_not_gt h) different
    have explicit : z < clip l r t := lower.trans_le (le_max_left _ _)
    simp [h,explicit,explicit.le]

private theorem bent_threshold {l r z : Point} {f : ℝ ≃o ℝ}
    (hx : z.1 ≠ l.1) (hy : z.2 ≠ l.2)
    (upper : z.1 < r.1 ∧ z.2 < r.2) (active : l.1 < z.1 ∨ l.2 < z.2) :
    ∃ τ : ℝ, ∀ t : ℝ,
      ((z.1 ≤ (window l r f t).1 ∧ z.2 ≤ (window l r f t).2) ↔ τ ≤ t) ∧
      ((z.1 < (window l r f t).1 ∧ z.2 < (window l r f t).2) ↔ τ < t) := by
  have alongX (t : ℝ) := clip_threshold upper.1 hx t
  have alongY (t : ℝ) := clip_threshold upper.2 hy (f t)
  have leY (t : ℝ) : z.2 ≤ f t ↔ f.symm z.2 ≤ t := by
    rw [← f.le_iff_le (x := f.symm z.2) (y := t), f.apply_symm_apply]
  have ltY (t : ℝ) : z.2 < f t ↔ f.symm z.2 < t := by
    rw [← f.lt_iff_lt (x := f.symm z.2) (y := t), f.apply_symm_apply]
  have conversion (τ t : ℝ) :
      (((z.1 ≤ (window l r f t).1 ∧ z.2 ≤ (window l r f t).2) ↔ τ ≤ t) ∧
       ((z.1 < (window l r f t).1 ∧ z.2 < (window l r f t).2) ↔ τ < t)) ↔
      ((((l.1 < z.1 → z.1 ≤ t) ∧ (l.2 < z.2 → f.symm z.2 ≤ t)) ↔ τ ≤ t) ∧
       (((l.1 < z.1 → z.1 < t) ∧ (l.2 < z.2 → f.symm z.2 < t)) ↔ τ < t)) := by
    change (((z.1 ≤ clip l.1 r.1 t ∧ z.2 ≤ clip l.2 r.2 (f t)) ↔ τ ≤ t) ∧
       ((z.1 < clip l.1 r.1 t ∧ z.2 < clip l.2 r.2 (f t)) ↔ τ < t)) ↔ _
    rw [(alongX t).1,(alongX t).2,(alongY t).1,(alongY t).2,leY t,ltY t]
  by_cases ax : l.1 < z.1
  · by_cases ay : l.2 < z.2
    · exact ⟨max z.1 (f.symm z.2), fun t => (conversion _ t).mpr (by simp [ax,ay])⟩
    · exact ⟨z.1, fun t => (conversion _ t).mpr (by simp [ax,ay])⟩
  · have ay := active.resolve_left ax
    exact ⟨f.symm z.2, fun t => (conversion _ t).mpr (by simp [ax,ay])⟩

private theorem bent_point_event {o l r : Point} {d : Dir} {f : ℝ ≃o ℝ} {p : Point}
    (valid : (Motion.bent o d l r f).valid) (hp : p ∈ interior (Motion.bent o d l r f).region)
    (hx : (chart o d p).1 ≠ l.1) (hy : (chart o d p).2 ≠ l.2) :
    let m := Motion.bent o d l r f
    ∃ t, p ∈ m.cutAt t ∧ ∀ a b, a ≤ b →
      (p ∈ (m.part a b).region → a ≤ t ∧ t ≤ b) ∧
      (a < t ∧ t < b → p ∈ interior (m.part a b).region) ∧
      (a < t ∧ b = t ∨ a = t ∧ t < b → p ∈ frontier (m.part a b).region) := by
  intro m
  let z := chart o d p
  let w := window l r f
  have inBand : z ∈ interior (band l r) := (chart_interior (fun _ => Iff.rfl) p).mp hp
  have pos : 0 ≤ l.1 ∧ 0 ≤ l.2 := ⟨valid.2.1.le,valid.2.2.1.le⟩
  obtain ⟨posX,posY,topX,topY,active⟩ := (open_band valid.1 pos).mp inBand
  obtain ⟨τ, timing⟩ := bent_threshold (f := f) hx hy ⟨topX,topY⟩ active
  obtain ⟨monotone,bounds,_⟩ := window_properties valid.1 f
  have before (t : ℝ) (ht : t < τ) : (w t).1 < z.1 ∨ (w t).2 < z.2 := by
    by_contra! no
    exact ht.not_ge ((timing t).1.mp no)
  have contact (t : ℝ) (ht : t ≤ τ) : (w t).1 ≤ z.1 ∨ (w t).2 ≤ z.2 := by
    by_contra! no
    exact ht.not_gt ((timing t).2.mp no)
  have precedes (t : ℝ) (hit : (w t).1 ≤ z.1 ∨ (w t).2 ≤ z.2) : t ≤ τ := by
    by_contra! late
    have above := (timing t).2.mpr late
    exact hit.elim above.1.not_ge above.2.not_ge
  have sliceInside (a b : ℝ) (ab : a ≤ b) :
      p ∈ interior (m.part a b).region ↔
        z.1 < (w b).1 ∧ z.2 < (w b).2 ∧ ((w a).1 < z.1 ∨ (w a).2 < z.2) := by
    have chartSlice (x : Point) : x ∈ (m.part a b).region ↔ chart o d x ∈ band (w a) (w b) :=
      Iff.rfl
    rw [chart_interior chartSlice p,
      open_band (monotone ab) ⟨pos.1.trans (bounds a).1.1,pos.2.trans (bounds a).1.2⟩]
    exact ⟨fun h => h.2.2, fun h => ⟨posX,posY,h⟩⟩
  have incl (a b : ℝ) (ab : a < b) (ha : a ≤ τ) (hb : τ ≤ b) :
      p ∈ (m.part a b).region := by
    have endBounds := (timing b).1.mpr hb
    change z ∈ band (w a) (w b)
    refine ⟨posX.le,posY.le,endBounds.1,endBounds.2,?_⟩
    rcases ha.lt_or_eq with ha | ha
    · exact (before a ha).imp (fun lt => ⟨lt.trans_le endBounds.1,lt.le⟩)
        (fun lt => ⟨lt.trans_le endBounds.2,lt.le⟩)
    · have above := (timing b).2.mpr (ha.symm ▸ ab)
      exact (contact a ha.le).imp (fun le => ⟨le.trans_lt above.1,le⟩)
        (fun le => ⟨le.trans_lt above.2,le⟩)
  refine ⟨τ, ?_, ?_⟩
  · have endBounds := (timing τ).1.mpr le_rfl
    change z ∈ cut l r (w τ)
    exact ⟨inBand,(contact τ le_rfl).imp
      (fun left => ⟨le_antisymm endBounds.1 left,posY.le,endBounds.2⟩)
      (fun left => ⟨le_antisymm endBounds.2 left,posX.le,endBounds.1⟩)⟩
  · intro a b ab
    refine ⟨?_,?_,?_⟩
    · intro mem
      change z ∈ band (w a) (w b) at mem
      exact ⟨precedes a (mem.2.2.2.2.imp And.right And.right),
        (timing b).1.mp ⟨mem.2.2.1,mem.2.2.2.1⟩⟩
    · rintro ⟨ha,hb⟩
      obtain ⟨upX,upY⟩ := (timing b).2.mpr hb
      exact (sliceInside a b ab).mpr ⟨upX,upY,before a ha⟩
    · intro edge
      rcases edge with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · subst b
        refine ⟨subset_closure (incl a τ ha ha.le le_rfl), ?_⟩
        intro hi
        obtain ⟨ux,uy,_⟩ := (sliceInside a τ ab).mp hi
        exact (lt_irrefl τ) ((timing τ).2.mp ⟨ux,uy⟩)
      · subst a
        refine ⟨subset_closure (incl τ b hb le_rfl hb.le), ?_⟩
        intro hi
        obtain ⟨_,_,old⟩ := (sliceInside τ b ab).mp hi
        have bounds := (timing τ).1.mpr le_rfl
        exact old.elim (fun left => left.not_ge bounds.1) (fun left => left.not_ge bounds.2)

private theorem chart_lower_avoided {o x q : ℝ} {sign : Bool}
    (avoid : x ≠ offset o q sign) : rel o sign x ≠ q := by
  intro eq
  apply avoid
  cases sign <;> simp only [rel,offset,if_true,if_false,Bool.false_eq_true] at eq ⊢ <;> linarith

/-- Away from the two chart lower-edge lines, every interior point of a
valid panel has a cut time. Slices containing that time strictly contain
the point in their interiors. A slice ending or starting at that time
puts the point on its frontier. -/
theorem motion_point_event {m : Motion} (valid : m.valid) :
    ∃ X Y : Finset ℝ, ∀ p ∈ interior m.region, p.1 ∉ X → p.2 ∉ Y →
      ∃ t, p ∈ m.cutAt t ∧ ∀ l u, l ≤ u →
        (p ∈ (m.part l u).region → l ≤ t ∧ t ≤ u) ∧
        (l < t ∧ t < u → p ∈ interior (m.part l u).region) ∧
        (l < t ∧ u = t ∨ l = t ∧ t < u → p ∈ frontier (m.part l u).region) := by
  classical
  cases m with
  | flat v l r b t =>
    exact ⟨∅,∅,fun p hp _ _ => ⟨coord p (!v),flat_point_event hp⟩⟩
  | bent o d l r f =>
    refine ⟨{offset o.1 l.1 d.1},{offset o.2 l.2 d.2},?_⟩
    intro p hp hx hy
    exact bent_point_event valid hp (chart_lower_avoided (by simpa using hx))
      (chart_lower_avoided (by simpa using hy))

open Lax610153.Spines

/-- A countable set of forbidden cut times can be avoided by deleting
countably many horizontal and vertical coordinate lines. -/
theorem motion_countable_avoid {m : Motion} (valid : m.valid) {T : Set ℝ} (times : T.Countable) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ t ∈ T, ∀ p ∈ m.cutAt t, p.1 ∈ Z ∨ p.2 ∈ Z := by
  classical
  choose A _ covers using fun t => (motion_cuts valid t).1
  let lines (t : ℝ) := (fun s : Segment => s.level) '' ((A t : Finset Segment) : Set Segment)
  let Z := ⋃ t ∈ T, lines t
  refine ⟨Z,times.biUnion (fun t _ => ((A t).finite_toSet.image _).countable),?_⟩
  intro t ht p hp
  obtain ⟨s, hs, ps⟩ := (covers t).1 p hp
  have line : s.level ∈ Z :=
    Set.mem_iUnion₂.mpr ⟨t,ht,Set.mem_image_of_mem _ hs⟩
  by_cases vertical : s.vertical
  · have same : p.1 = s.level := by
      rw [points,if_pos vertical] at ps
      exact Set.mem_singleton_iff.mp ps.1
    exact Or.inl (same.symm ▸ line)
  · have same : p.2 = s.level := by
      rw [points,if_neg vertical,trace] at ps
      exact Set.mem_singleton_iff.mp ps.2
    exact Or.inr (same.symm ▸ line)

end Lax610153Proofs
