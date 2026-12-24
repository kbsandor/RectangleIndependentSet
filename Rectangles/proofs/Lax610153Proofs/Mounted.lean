import Lax610153.Subdivision
import Lax610153Proofs.PairingTheorem
import Lax610153Proofs.PanelSweeps

/-!
# Mount the geometric panel sweeps on their motions
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Lines Lax610153.Shapes Lax610153.ChainShapes
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups
open Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks
open Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma
open Lax610153.Sweeps Lax610153.Schedules Lax610153.Pieces Lax610153.Copies
open Lax610153.Provisional Lax610153.Slices Lax610153.Subdivision

variable {B R : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell} {L : Cell → Labels}
variable {C : Set Cell} {w : Stroke} {x : ℝ}

private structure MountedPanel (M : Set Rod) (E : Set Stroke) (C : Set Cell) (L : Cell → Labels)
    (J : Set Rod) (m : Motion) : Prop where
  valid : m.valid
  region : m.region = area C
  fits : ∀ w ∈ E, w.tip.rod ∉ M → ∀ x, AtBase M w.tip.rod x →
    supported w.tip x (area C) → m.fits w x
  schedule : Schedule M E C J m.time m.readPort m.cutAt
  pieces : ∀ t, small (m.cutAt t)
  realizes : Realizes M E C L m.time m.readPort m.cutAt

private theorem restrict_schedule {I J : Set Rod} {time : Stroke → ℝ} {read : Rod → ℝ → ℝ}
    {cuts : ℝ → Region} (sub : I ⊆ J) (h : Schedule M E C J time read cuts) :
    Schedule M E C I time read cuts :=
  ⟨fun i hi => h.clocks i (sub hi), h.distinct, h.interior, h.at_event,
    fun w hw i hi => h.reads w hw i (sub hi)⟩

private theorem direction_from_tip {e : Tip} {a : Bool}
    (inside : x ∈ Set.Ioo e.rod.bar.lo e.rod.bar.hi) (pos : 0 < rel x a (tipCoord e)) :
    e.high = a := by
  cases h : e.high <;> cases a <;> simp [rel, tipCoord, h] at pos ⊢ <;>
    linarith [inside.1, inside.2]

private theorem bent_fits (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hr : R ∈ C)
    {o l r : Point} {a : Dir} {f : ℝ ≃o ℝ}
    (axes : ∀ v x, axisOf M (labelsOf (L R)) v x → x = coord o v)
    (shape : Bent C L o a l r) (hw : w ∈ E) (iw : w.tip.rod ∉ M) (bx : AtBase M w.tip.rod x)
    (held : supported w.tip x (area C)) (pass : passes f (sideOf w) (baseCoord o a w) (tipHeight o a w)) :
    (Motion.bent o a l r f).fits w x := by
  obtain ⟨i, hi, _, iv, level, _⟩ := arm_port c ne hc hw iw bx held
  have base : x = coord o (!sideOf w) :=
    level.trans (axes _ _ ⟨_, port_label c ne hc hi hr, i, hi.1, rfl, iv, rfl⟩)
  obtain ⟨mid, pos, height, stick, _⟩ := projected_arm c ne hc hr axes shape hw iw bx held
  have tipPos : 0 < rel x (sign a (!sideOf w)) (tipCoord w.tip) := by
    rw [base]
    exact pos
  exact ⟨base, direction_from_tip (arm_base_inside c hw iw bx) tipPos, mid, pos, height, stick, pass⟩

private theorem flat_fits (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hr : R ∈ C)
    {v : Bool} {l r b t : ℝ} (no : ¬HasAxis M (labelsOf (L R)) (!v))
    (shape : Straight C L v l r b t) (hw : w ∈ E) (iw : w.tip.rod ∉ M) (bx : AtBase M w.tip.rod x)
    (held : supported w.tip x (area C)) :
    (Motion.flat v l r b t).fits w x := by
  obtain ⟨i, hi, _, dir, _, _⟩ := arm_port c ne hc hw iw bx held
  have ori : i.bar.vertical = v := by
    by_contra diff
    have other := Bool.eq_not_of_ne diff
    exact no ⟨i.bar.level, _, port_label c ne hc hi hr, i, hi.1, rfl, other, rfl⟩
  have side : sideOf w = !v := by
    simpa only [dir, Bool.not_not] using congrArg Bool.not ori
  exact ⟨side, shape.height, shape.region ▸ held.1⟩

private theorem mount_chain (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) {J : Set Rod} (sub : J ⊆ ports C M) :
    ∃ m, MountedPanel M E C L J m := by
  obtain ⟨R, hr⟩ := (grouped_tiling c).nonempty C (Or.inl hc)
  by_cases both : ∀ v, HasAxis M (labelsOf (L R)) v
  · obtain ⟨o, a, l, r, axes, shape⟩ := bent_chain c ne hc hr both
    obtain ⟨f, affine, pieces, pass, distinct⟩ := provisional_order c ne hc hr axes shape
    have pos := bent_positive c ne hc hr both axes shape
    refine ⟨.bent o a l r f, ⟨shape.proper.le, pos.1, pos.2, affine⟩,
      Set.ext (fun z => (shape.region z).symm), ?_,
      restrict_schedule sub (bent_schedule c ne hc hr axes shape affine pass distinct),
      moving_small shape.positive shape.proper.le o a f, ?_⟩
    · intro w hw iw x bx held
      exact bent_fits c ne hc hr axes shape hw iw bx held (pass w ⟨hw, iw, x, bx, held⟩)
    · exact Or.inr (Or.inr ⟨o, a, l, r, f, shape, pos.1, pos.2, fun Q hq v x => by
        rw [← at_label_pair c ne hc hr hq]
        exact axes v x, affine, pieces, pass, rfl, rfl, rfl⟩)
  · push Not at both
    obtain ⟨v, no⟩ := both
    have miss : ¬HasAxis M (labelsOf (L R)) (!(!v)) := by simpa using no
    obtain ⟨l, r, b, t, shape⟩ := straight_chain c ne hc hr miss
    refine ⟨.flat (!v) l r b t, ⟨shape.width, shape.height.le⟩, ?_,
      fun w hw iw x bx held => flat_fits c ne hc hr miss shape hw iw bx held,
      restrict_schedule sub (parallel_schedule c ne hc hr miss shape), cross_small _ shape.width,
      Or.inr (Or.inl ⟨_, _, _, _, _, shape, rfl, rfl, rfl⟩)⟩
    simp only [Motion.region, if_pos shape.height, shape.region]

private theorem mount_aside (c : Plan B D M E F L) (hr : R ∈ F) (J : Set Rod) :
    ∃ m, MountedPanel M E {R} L J m := by
  have tile := (c.tiles R).mp hr
  have none : carried M E {R} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro w ⟨hw, iw, x, bx, held⟩
    exact Set.disjoint_left.mp (singleton_clear tile)
      (held.1 (tip_in_arm _ (arm_base_inside c hw iw bx)))
      (Set.mem_iUnion₂.mpr ⟨_, in_plan c hw, ray_origin _⟩)
  have absent (w : Stroke) (hw : w ∈ carried M E {R}) : False :=
    (Set.eq_empty_iff_forall_notMem.mp none) w hw
  let m := Motion.flat true R.x.lo R.x.hi R.y.lo R.y.hi
  have eq : area {R} = slab true R.x.lo R.x.hi R.y.lo R.y.hi := by
    change area {R} = boxSet R
    simp [area]
  refine ⟨m, ⟨tile.size.1, tile.size.2.le⟩, ?_, ?_,
    ⟨fun _ _ => id_clock, fun _ h => (absent _ h).elim, ?_, ?_, fun w h => (absent w h).elim⟩,
    cross_small _ tile.size.1, Or.inl ⟨R, rfl, none, rfl⟩⟩
  · simp only [m, Motion.region, if_pos tile.size.2, eq]
  · exact fun w hw iw x bx held => (absent w ⟨hw, iw, x, bx, held⟩).elim
  · intro t z h
    rw [eq, interior_slab]
    exact ⟨h.1, h.2.1.symm ▸ h.2.2⟩
  · exact fun w hw iw x bx held => (absent w ⟨hw, iw, x, bx, held⟩).elim

theorem layout_exists {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
    {L : Cell → Labels} (c : Plan B D M E F L) (ne : M.Nonempty) :
    ∃ A : Layout B, A.D = D ∧ A.M = M ∧ A.E = E := by
  classical
  let U := blocks F L (good B M E L F)
  obtain ⟨P, til⟩ := assemble_panels c ne
  have each (C : Set Cell) (hc : C ∈ U) : ∃ m, MountedPanel M E C L (P C) m := by
    rcases hc with ch | ⟨R, hr, rfl⟩
    · apply mount_chain c ne ch
      intro i hi
      obtain ⟨hm, ⟨l, r, lt, eq⟩, _⟩ := til.portData C (Or.inl ch) i hi
      exact ⟨hm, l, by rw [eq]; exact ⟨le_rfl, lt.le⟩⟩
    · exact mount_aside c hr.1 (P _)
  let m (C : Set Cell) : Motion := if hc : C ∈ U then (each C hc).choose else .flat true 0 1 0 0
  have mounted (C : Set Cell) (hc : C ∈ U) : MountedPanel M E C L (P C) (m C) := by
    simpa only [m, dif_pos hc] using (each C hc).choose_spec
  exact ⟨⟨D, M, E, F, L, U, P, m, c, til,
    ⟨fun C hc => (mounted C hc).schedule, fun C hc => (mounted C hc).pieces⟩,
    fun C hc => (mounted C hc).valid, fun C hc => (mounted C hc).region,
    fun C hc => (mounted C hc).fits, fun C hc => (mounted C hc).realizes⟩, rfl, rfl, rfl⟩

end Lax610153Proofs
