import Lax610153Proofs.PairingTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Sectors Lax610153.Groups Lax610153.Patterns
open Lax610153.Atlas Lax610153.Panels Lax610153.Ports Lax610153.PanelLemma
open Lax610153.Shapes Lax610153.ChainShapes Lax610153.Sweeps Lax610153.Pieces
open Lax610153.Schedules Lax610153.Transfer Lax610153.Copies Lax610153.Provisional
open Lax610153.Combs Lax610153.Mixed

variable {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
variable {L : Cell → Labels} {C : Set Cell} {U : Set (Set Cell)} {P : Set Cell → Set Rod}
variable {times : Set Cell → Stroke → ℝ} {read : Entry → ℝ → ℝ}
variable {cuts : Set Cell → ℝ → Region}
variable {ι : Type} {S : ι → Segment} {q : State ι} {d₀ : ℕ}

private theorem band_inside_avoids_lower {l r z : Point} (hp : z ∈ interior (band l r))
    (hx : z.1 ≤ l.1) (hy : z.2 ≤ l.2) : False := by
  have sub : band l r ⊆ (Set.Iio l.1 ×ˢ Set.Iio l.2)ᶜ := by
    intro y h hy'
    rcases h.2.2.2.2 with a | b
    · exact (not_lt_of_ge a.2) hy'.1
    · exact (not_lt_of_ge b.2) hy'.2
  have h := interior_mono sub hp
  rw [interior_compl, closure_prod_eq, closure_Iio, closure_Iio] at h
  exact h ⟨hx, hy⟩

private theorem cut_at_lower (l r : Point) : cut l r l = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  rcases hz.2 with hx | hy
  · exact band_inside_avoids_lower hz.1 hx.1.le hx.2.2
  · exact band_inside_avoids_lower hz.1 hy.2.2 hy.1.le

private theorem cut_at_upper (l r : Point) : cut l r r = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨_, _, hx, hy⟩ := band_inside hz.1
  rcases hz.2 with ex | ey
  · exact hx.ne ex.1
  · exact hy.ne ey.1

private theorem cross_tails (v : Bool) (l r b t : ℝ) :
    (∀ y ≤ b, crossCut v l r b t y = ∅) ∧
    ∀ y ≥ t, crossCut v l r b t y = ∅ := by
  constructor
  · intro y hy
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ h => (not_lt_of_ge hy) h.2.2.1
  · intro y hy
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ h => (not_lt_of_ge hy) h.2.2.2

private theorem moving_tails (o : Point) (a : Dir) {l r : Point} (lr : l ≤ r) (f : ℝ ≃o ℝ) :
    (∀ y ≤ min l.1 (f.symm l.2), moving o a l r f y = ∅) ∧
    ∀ y ≥ max r.1 (f.symm r.2), moving o a l r f y = ∅ := by
  constructor
  · intro y hy
    have hx : y ≤ l.1 := hy.trans (min_le_left _ _)
    have hf : f y ≤ l.2 := by
      simpa only [OrderIso.apply_symm_apply] using f.monotone (hy.trans (min_le_right _ _))
    have hw : window l r f y = l := Prod.ext
      (max_eq_left ((min_le_left _ _).trans hx))
      (max_eq_left ((min_le_left _ _).trans hf))
    rw [moving, hw, cut_at_lower, Set.preimage_empty]
  · intro y hy
    have hx : r.1 ≤ y := (le_max_left _ _).trans hy
    have hf : r.2 ≤ f y := by
      simpa only [OrderIso.apply_symm_apply] using f.monotone ((le_max_right _ _).trans hy)
    have hw : window l r f y = r := by
      apply Prod.ext
      · change max l.1 (min y r.1) = r.1
        rw [min_eq_right hx, max_eq_right lr.1]
      · change max l.2 (min (f y) r.2) = r.2
        rw [min_eq_right hf, max_eq_right lr.2]
    rw [moving, hw, cut_at_upper, Set.preimage_empty]

private theorem realized_tails {time : Stroke → ℝ} {clock : Rod → ℝ → ℝ}
    {cutAt : ℝ → Region} (h : Realizes M E C L time clock cutAt) :
    ∃ l r : ℝ, (∀ y ≤ l, cutAt y = ∅) ∧ ∀ y ≥ r, cutAt y = ∅ := by
  rcases h with ⟨R, _, _, rfl⟩ | ⟨v, l, r, b, t, _, _, _, rfl⟩ |
    ⟨o, a, l, r, f, shape, _, _, _, _, _, _, _, _, rfl⟩
  · exact ⟨R.y.lo, R.y.hi, cross_tails true R.x.lo R.x.hi R.y.lo R.y.hi⟩
  · exact ⟨b, t, cross_tails v l r b t⟩
  · exact ⟨min l.1 (f.symm l.2), max r.1 (f.symm r.2), moving_tails o a shape.proper.le f⟩

/-- Every panel admits two copy indices. Its real ports use distinct indices;
unused indices serve as dummy copies of the same bounded time interval. -/
theorem bounded_copies (stage : Stage S d₀ q B D M E F L U P times read cuts)
    (hc : C ∈ U) :
    ∃ a b : ℝ, a < b ∧
      (∀ w ∈ carried M E C, times C w ∈ Set.Ioo a b) ∧
      (∀ i ∈ P C, ∀ x ∈ port C i, read (C, i) x ∈ Set.Ioo a b) ∧
      (∀ t ∉ Set.Ioo a b, cuts C t = ∅) ∧ Nonempty (↥(P C) ↪ Bool) := by
  classical
  let eventTimes := times C '' carried M E C
  let portTimes := ⋃ i ∈ P C, read (C, i) '' port C i
  obtain ⟨finitePorts, cardPorts⟩ := stage.panels.portCount C hc
  have compactEvents : IsCompact eventTimes := by
    have finite : (carried M E C).Finite :=
      (drawn_info stage.plan.done.1).1.subset fun _ hw => hw.1
    exact (finite.image (times C)).isCompact
  have compactPorts : IsCompact portTimes := finitePorts.isCompact_biUnion fun i hi => by
    obtain ⟨_, ⟨l, r, _, eq⟩, _⟩ := stage.panels.portData C hc i hi
    rw [eq]
    exact isCompact_Icc.image ((stage.timed.schedule C hc).clocks i hi).cont
  have compact := compactEvents.union compactPorts
  obtain ⟨lo, low⟩ := compact.bddBelow
  obtain ⟨hi, high⟩ := compact.bddAbove
  obtain ⟨cl, cr, lower, upper⟩ := realized_tails (stage.shapes C hc)
  let a := min lo (min cl 0) - 1
  let b := max hi (max cr 0) + 1
  have ab : a < b := by
    have ha : min lo (min cl 0) ≤ 0 := (min_le_right _ _).trans (min_le_right _ _)
    have hb : 0 ≤ max hi (max cr 0) := (le_max_right _ _).trans (le_max_right _ _)
    dsimp [a, b]
    linarith
  have aLow : a < lo := by
    dsimp [a]
    linarith [min_le_left lo (min cl 0)]
  have bHigh : hi < b := by
    dsimp [b]
    linarith [le_max_left hi (max cr 0)]
  have bounds {x : ℝ} (hx : x ∈ eventTimes ∪ portTimes) : x ∈ Set.Ioo a b :=
    ⟨aLow.trans_le (low hx), (high hx).trans_lt bHigh⟩
  refine ⟨a, b, ab, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact bounds (Or.inl (Set.mem_image_of_mem _ hw))
  · intro i hi x hx
    exact bounds (Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_image_of_mem _ hx⟩))
  · intro t ht
    by_cases h : t ≤ a
    · apply lower t (h.trans _)
      dsimp [a]
      linarith [(min_le_right lo (min cl 0)).trans (min_le_left cl 0)]
    · have b_le_t : b ≤ t := le_of_not_gt (fun hb => ht ⟨lt_of_not_ge h, hb⟩)
      have cr_le_b : cr ≤ b := by
        dsimp [b]
        linarith [(le_max_left cr 0).trans (le_max_right hi (max cr 0))]
      exact upper t (cr_le_b.trans b_le_t)
  · let := finitePorts.fintype
    apply Function.Embedding.nonempty_of_card_le
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Fintype.card_bool]
    exact cardPorts

end Lax610153Proofs
