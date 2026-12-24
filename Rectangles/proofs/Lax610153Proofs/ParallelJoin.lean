import Lax610153Proofs.ParallelSides

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns
open Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms
open Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs

variable {B R Q : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell} {L : Cell → Labels}

private theorem order_two_ends {I : Interval ℝ} (ord : I.lo < I.hi)
    {x y : ℝ} (ne : x ≠ y) (hx : ∃ a, edge I a = x) (hy : ∃ a, edge I a = y) :
    I.lo = min x y ∧ I.hi = max x y := by
  obtain ⟨a, ax⟩ := hx
  obtain ⟨b, by'⟩ := hy
  cases a <;> cases b <;> simp only [edge, Bool.false_eq_true, if_false, if_true] at ax by'
  · exact (ne (ax.symm.trans by')).elim
  · subst x y
    exact ⟨(min_eq_right ord.le).symm, (max_eq_left ord.le).symm⟩
  · subst x y
    exact ⟨(min_eq_left ord.le).symm, (max_eq_right ord.le).symm⟩
  · exact (ne (ax.symm.trans by')).elim

private theorem interval_from_bounds {I J : Interval ℝ}
    (lo : I.lo = J.lo) (hi : I.hi = J.hi) : I = J := by
  cases I
  cases J
  simp_all

private theorem proper_normal (t : proper R) (v : Bool) :
    (normalAxis R v).lo < (normalAxis R v).hi := by
  cases v
  · exact t.2
  · exact t.1

private theorem corner_normal_edge (R : Cell) (d : Dir) (v : Bool) :
    edge (normalAxis R v) (sign d v) = coord (corner R d) v := by
  cases v <;> rfl

theorem stop_off_own_spine (c : Plan B D M E F L) {i : Rod}
    (hi : i ∈ M) {w : Stroke} (hw : w ∈ E) (label : w.tip.rod.label = i.label)
    (dir : i.bar.vertical = !w.tip.rod.bar.vertical) :
    coord (stopAt w) i.bar.vertical ≠ i.bar.level := by
  have he : w.tip ∈ tips D := (drawn_info c.done.1).2.1 (Set.mem_image_of_mem _ hw)
  have diff : w.tip.rod ≠ i := by
    intro eq
    have clash := (congrArg (fun j : Rod => j.bar.vertical) eq).trans dir
    cases hv : w.tip.rod.bar.vertical <;> simp [hv] at clash
  intro level
  have onLine : along i.bar (axis i.bar (stopAt w)) = stopAt w := by
    cases hv : i.bar.vertical <;> simp [along, axis, coord, hv] at level ⊢
    all_goals rw [← level]
  exact ray_misses_sibling c.diagram he (c.spines.sub hi) label diff w.pos.le _ onLine.symm

theorem section_join {v : Bool} (c : Plan B D M E F L) (ne : M.Nonempty)
    (hr : R ∈ good B M E L F) (hq : Q ∈ good B M E L F)
    (no : ¬ HasAxis M (labelsOf (L R)) (!v)) (j : Join L R Q) :
    normalAxis R v = normalAxis Q v := by
  have tR := (c.tiles R).mp hr.1
  have tQ := (c.tiles Q).mp hq.1
  have agree := join_labels c hr.1 hq.1 (good_two c ne hr) (good_two c ne hq) j
  have noQ : ¬ HasAxis M (labelsOf (L Q)) (!v) := agree ▸ no
  obtain ⟨_, d, e, hd, _, eq⟩ := j
  obtain ⟨w, hw, stop⟩ := (corner_mixed_iff c hr.1 d).mp hd
  change stopAt w = corner R d at stop
  obtain ⟨_, i, hi, label, orient, _⟩ := good_outgoing c hr hw stop.symm
  have labR : some i.label ∈ labelsOf (L R) := by
    rw [label]
    refine ⟨d, ?_⟩
    cases w.tip.rod.bar.vertical
    · exact Or.inl rfl
    · exact Or.inr rfl
  have labQ : some i.label ∈ labelsOf (L Q) := agree ▸ labR
  have ori : i.bar.vertical = v := by
    by_contra h
    have opp : i.bar.vertical = !v := by cases hi' : i.bar.vertical <;> cases v <;> simp [hi'] at h ⊢
    exact no ⟨i.bar.level, _, labR, i, hi, rfl, opp, rfl⟩
  have faceR : ∃ a, edge (normalAxis R v) a = i.bar.level := by
    simpa only [Faces, ori] using (parallel_sides c ne hr no).2.1 i hi labR
  have faceQ : ∃ a, edge (normalAxis Q v) a = i.bar.level := by
    simpa only [Faces, ori] using (parallel_sides c ne hq noQ).2.1 i hi labQ
  have m : Carrier B D E (stopAt w) w.tip.rod.bar.vertical (some w.tip.rod.label) :=
    ⟨w.tip.rod, (drawn_info c.done.1).2.1 (Set.mem_image_of_mem _ hw), rfl, rfl, stop_on_line hw⟩
  have both := corner_carriers tR (c.labels R tR) d
  have own : Carrier B D E (corner R d) w.tip.rod.bar.vertical (nameAt (L R) d w.tip.rod.bar.vertical) := by
    cases w.tip.rod.bar.vertical
    · exact both.1
    · exact both.2
  rw [← stop] at own
  have name : w.tip.rod.label = i.label :=
    Option.some.inj ((carrier_unique c.diagram m own).trans label.symm)
  have diff := stop_off_own_spine c hi hw name orient
  rw [ori] at diff
  have touchR : ∃ a, edge (normalAxis R v) a = coord (stopAt w) v :=
    ⟨sign d v, (corner_normal_edge R d v).trans (congrArg (fun p => coord p v) stop.symm)⟩
  have touchQ : ∃ a, edge (normalAxis Q v) a = coord (stopAt w) v :=
    ⟨sign e v, (corner_normal_edge Q e v).trans (congrArg (fun p => coord p v) (stop.trans eq).symm)⟩
  have eqR := order_two_ends (proper_normal tR.size v) diff touchR faceR
  have eqQ := order_two_ends (proper_normal tQ.size v) diff touchQ faceQ
  exact interval_from_bounds (eqR.1.trans eqQ.1.symm) (eqR.2.trans eqQ.2.symm)

end Lax610153Proofs
