import Lax610153Proofs.CornerSupport
import Lax610153.Spines

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Spines

private theorem finite_quadrant_union (T : Finset Region) (reg : ∀ R ∈ T, IsRegion R)
    (p : Point) (r u : Bool) :
    IsRegion (⋃ R ∈ T, R) ∧
      (quadrant (⋃ R ∈ T, R) p r u ↔ ∃ R ∈ T, quadrant R p r u) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have emptyRegion : IsRegion (∅ : Region) :=
      ⟨0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩
    refine ⟨by simpa using emptyRegion, ?_⟩
    constructor
    · rintro ⟨δ, pos, near⟩
      obtain ⟨t, ht, td⟩ := exists_between pos
      simpa using near t ⟨ht, td⟩ t ⟨ht, td⟩
    · simp
  | @insert R T fresh ih =>
    have head := reg R (Finset.mem_insert_self _ _)
    obtain ⟨tail, member⟩ := ih (fun Q hQ => reg Q (Finset.mem_insert_of_mem hQ))
    rw [Finset.set_biUnion_insert, quadrant_union_iff head tail, member]
    refine ⟨region_union head tail, ?_⟩
    constructor
    · rintro (q | ⟨Q, hQ, q⟩)
      · exact ⟨R, Finset.mem_insert_self _ _, q⟩
      · exact ⟨Q, Finset.mem_insert_of_mem hQ, q⟩
    · rintro ⟨Q, hQ, q⟩
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact Or.inl q
      · exact Or.inr ⟨Q, hQ, q⟩

private theorem occupancy_unique {T : Finset Region}
    (reg : ∀ R ∈ T, IsRegion R) (apart : (T : Set Region).PairwiseDisjoint interior)
    {p : Point} {r u : Bool} {R Q : Region} (hR : R ∈ T) (hQ : Q ∈ T)
    (atR : quadrant R p r u) (atQ : quadrant Q p r u) : R = Q := by
  by_contra ne
  obtain ⟨d, dPos, nearR⟩ := quadrant_local (reg R hR) p r u
  obtain ⟨e, ePos, nearQ⟩ := quadrant_local (reg Q hQ) p r u
  obtain ⟨x, xPos, small⟩ := exists_between (lt_min dPos ePos)
  have xR : x ∈ Set.Ioo 0 d := ⟨xPos, small.trans_le (min_le_left _ _)⟩
  have xQ : x ∈ Set.Ioo 0 e := ⟨xPos, small.trans_le (min_le_right _ _)⟩
  exact Set.disjoint_left.mp (apart hR hQ ne)
    ((nearR x xR x xR).1.mpr atR) ((nearQ x xQ x xQ).1.mpr atQ)

private theorem continuous_quadrant_offset (a : ℝ) (r : Bool) :
    Continuous (fun x => offset a x r) := by
  cases r
  · exact continuous_const.sub continuous_id
  · exact continuous_const.add continuous_id

private theorem closed_patch {P : Region} (closed : IsClosed P) {p : Point} {r u : Bool}
    {δ : ℝ} (pos : 0 < δ)
    (near : ∀ x ∈ Set.Ioo 0 δ, ∀ y ∈ Set.Ioo 0 δ,
      (offset p.1 x r, offset p.2 y u) ∈ P) :
    ∀ x ∈ Set.Icc 0 δ, ∀ y ∈ Set.Icc 0 δ,
      (offset p.1 x r, offset p.2 y u) ∈ P := by
  let f (z : Point) : Point := (offset p.1 z.1 r, offset p.2 z.2 u)
  have cont : Continuous f :=
    ((continuous_quadrant_offset p.1 r).comp continuous_fst).prodMk
      ((continuous_quadrant_offset p.2 u).comp continuous_snd)
  have sub : Set.Ioo (0 : ℝ) δ ×ˢ Set.Ioo (0 : ℝ) δ ⊆ f ⁻¹' P :=
    fun z hz => near z.1 hz.1 z.2 hz.2
  have cl := closure_minimal sub (closed.preimage cont)
  rw [closure_prod_eq, closure_Ioo pos.ne] at cl
  exact fun x hx y hy => cl (show (x, y) ∈ Set.Icc 0 δ ×ˢ Set.Icc 0 δ from ⟨hx, hy⟩)

private theorem offset_interval {δ : ℝ} (p : Point) (positive vertical : Bool) (pos : 0 < δ) :
    ∃ e : Segment, ∀ q ∈ points e, ∃ t ∈ Set.Icc 0 δ,
      q = if vertical then (p.1, offset p.2 t positive) else (offset p.1 t positive, p.2) := by
  let a := if vertical then p.2 else p.1
  let level := if vertical then p.1 else p.2
  let l := if positive then a else a - δ
  let h := if positive then a + δ else a
  have lt : l < h := by cases positive <;> simp [l, h] <;> linarith
  let e : Segment := ⟨vertical, l, h, level, lt⟩
  have offsetEq (x : ℝ) (hx : x ∈ Set.Icc l h) : ∃ t ∈ Set.Icc 0 δ, x = offset a t positive := by
    cases positive
    · have low : a - δ ≤ x := hx.1
      have high : x ≤ a := hx.2
      refine ⟨a - x, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp [offset]
      linarith
    · have low : a ≤ x := hx.1
      have high : x ≤ a + δ := hx.2
      refine ⟨x - a, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp [offset]
      linarith
  refine ⟨e, fun q hq => ?_⟩
  cases vertical
  · have data : q.1 ∈ Set.Icc l h ∧ q.2 = p.2 := hq
    obtain ⟨t, ht, eq⟩ := offsetEq q.1 data.1
    exact ⟨t, ht, Prod.ext eq data.2⟩
  · have data : q.1 = p.1 ∧ q.2 ∈ Set.Icc l h := hq
    obtain ⟨t, ht, eq⟩ := offsetEq q.2 data.2
    exact ⟨t, ht, Prod.ext data.1 eq⟩

private theorem adjacent_patch_contact {R Q : Region} (closedR : IsClosed R) (closedQ : IsClosed Q)
    {p : Point} {r u r' u' : Bool} (adjacent : r = r' ∨ u = u')
    (atR : quadrant R p r u) (atQ : quadrant Q p r' u') :
    ∃ e : Segment, points e ⊆ R ∩ Q := by
  obtain ⟨d, dPos, nearR⟩ := atR
  obtain ⟨e, ePos, nearQ⟩ := atQ
  let δ := min d e
  have pos : 0 < δ := lt_min dPos ePos
  have onlyR := closed_patch closedR dPos nearR
  have onlyQ := closed_patch closedQ ePos nearQ
  have toR {x : ℝ} (hx : x ∈ Set.Icc 0 δ) : x ∈ Set.Icc 0 d :=
    ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
  have toQ {x : ℝ} (hx : x ∈ Set.Icc 0 δ) : x ∈ Set.Icc 0 e :=
    ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
  have zero : (0 : ℝ) ∈ Set.Icc 0 δ := ⟨le_rfl, pos.le⟩
  rcases adjacent with same | same
  · subst r'
    obtain ⟨s, along⟩ := offset_interval p r false pos
    refine ⟨s, fun q hq => ?_⟩
    obtain ⟨t, ht, eq⟩ := along q hq
    rw [eq]
    exact ⟨by simpa [offset] using onlyR t (toR ht) 0 (toR zero),
      by simpa [offset] using onlyQ t (toQ ht) 0 (toQ zero)⟩
  · subst u'
    obtain ⟨s, along⟩ := offset_interval p u true pos
    refine ⟨s, fun q hq => ?_⟩
    obtain ⟨t, ht, eq⟩ := along q hq
    rw [eq]
    exact ⟨by simpa [offset] using onlyR 0 (toR zero) t (toR ht),
      by simpa [offset] using onlyQ 0 (toQ zero) t (toQ ht)⟩

private theorem corner_changes {P : Region} {z : Point × Bool} (hz : z ∈ corners P) :
    (∃ u, ¬ (quadrant P z.1 true u ↔ quadrant P z.1 false u)) ∧
    (∃ r, ¬ (quadrant P z.1 r true ↔ quadrant P z.1 r false)) := by
  constructor
  · by_contra no
    have same (u : Bool) : quadrant P z.1 true u ↔ quadrant P z.1 false u := by
      by_contra diff
      exact no ⟨u, diff⟩
    simp only [corners, Set.mem_ofPred_eq] at hz
    rw [propext (same true), propext (same false)] at hz
    tauto
  · by_contra no
    have same (r : Bool) : quadrant P z.1 r true ↔ quadrant P z.1 r false := by
      by_contra diff
      exact no ⟨r, diff⟩
    simp only [corners, Set.mem_ofPred_eq] at hz
    rw [propext (same true), propext (same false)] at hz
    tauto

/-- The corner grid bound needs only comparisons across an axis. The
two coordinate projections use different neighboring quadrant pairs. -/
theorem corner_grid_bound_adjacent (F : Finset Region) (reg : ∀ R ∈ F, IsRegion R)
    {U : Region}
    (preserves : ∀ (p : Point) (r u r' u' : Bool), r = r' ∨ u = u' →
      (∀ R ∈ F, quadrant R p r u ↔ quadrant R p r' u') →
      (quadrant U p r u ↔ quadrant U p r' u')) :
    sides U ≤ 2*(∑ R ∈ F, sides R)^2 := by
  classical
  let C := ⋃ R ∈ F, corners R
  let X := (fun z : Point × Bool => z.1.1) '' C
  let Y := (fun z : Point × Bool => z.1.2) '' C
  have finite : C.Finite := F.finite_toSet.biUnion fun R hR => corners_finite (reg R hR)
  have count : C.ncard ≤ ∑ R ∈ F, sides R := F.set_ncard_biUnion_le _
  have xc : X.ncard ≤ ∑ R ∈ F, sides R := (Set.ncard_image_le finite).trans count
  have yc : Y.ncard ≤ ∑ R ∈ F, sides R := (Set.ncard_image_le finite).trans count
  let G := (X ×ˢ Y) ×ˢ (Set.univ : Set Bool)
  have finiteG : G.Finite := ((finite.image _).prod (finite.image _)).prod Set.finite_univ
  have incl : corners U ⊆ G := by
    intro z hz
    obtain ⟨⟨u, across⟩, ⟨r, up⟩⟩ := corner_changes hz
    refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
    · by_contra missing
      apply across
      apply preserves _ _ _ _ _ (Or.inr rfl)
      intro R hR
      by_contra diff
      obtain ⟨w, hw, eq⟩ := (corner_projection (reg R hR) z.1).1 ⟨u, diff⟩
      exact missing ⟨w, Set.mem_iUnion₂.mpr ⟨R, hR, hw⟩, eq⟩
    · by_contra missing
      apply up
      apply preserves _ _ _ _ _ (Or.inl rfl)
      intro R hR
      by_contra diff
      obtain ⟨w, hw, eq⟩ := (corner_projection (reg R hR) z.1).2 ⟨r, diff⟩
      exact missing ⟨w, Set.mem_iUnion₂.mpr ⟨R, hR, hw⟩, eq⟩
  calc
    sides U ≤ G.ncard := Set.ncard_le_ncard incl finiteG
    _ = X.ncard * Y.ncard * 2 := by simp [G, Set.ncard_prod]
    _ ≤ (∑ R ∈ F, sides R) * (∑ R ∈ F, sides R) * 2 :=
      Nat.mul_le_mul_right 2 (Nat.mul_le_mul xc yc)
    _ = _ := by ring

/-- The parent region and tiles incident to cross-partition adjacencies
supply the supporting coordinates of the union of the selected tiles. -/
theorem rim_boundary {P : Region} (reg : IsRegion P) (tiles A K : Finset Region)
    (tileReg : ∀ R ∈ tiles, IsRegion R) (cover : (⋃ R ∈ tiles, R) = P)
    (apart : (tiles : Set Region).PairwiseDisjoint interior)
    (subA : A ⊆ tiles) (subK : K ⊆ tiles)
    (acrossCut : ∀ R ∈ A, ∀ Q ∈ tiles, Q ∉ A →
      (∃ e : Segment, points e ⊆ R ∩ Q) → R ∈ K ∨ Q ∈ K) :
    sides (⋃ R ∈ A, R) ≤ 2*(sides P + ∑ R ∈ K, sides R)^2 := by
  classical
  let D := ⋃ R ∈ A, R
  let F := insert P K
  have commonRegion (R : Region) (hR : R ∈ F) : IsRegion R := by
    rcases Finset.mem_insert.mp hR with rfl | hR
    · exact reg
    · exact tileReg R (subK hR)
  have price : (∑ R ∈ F, sides R) ≤ sides P + ∑ R ∈ K, sides R := by
    by_cases old : P ∈ K
    · rw [show F = K from Finset.insert_eq_of_mem old]
      exact Nat.le_add_left _ _
    · exact (Finset.sum_insert old).le
  have transfer (p : Point) (r u r' u' : Bool) (adj : r = r' ∨ u = u')
      (agree : ∀ R ∈ F, quadrant R p r u ↔ quadrant R p r' u')
      (before : quadrant D p r u) : quadrant D p r' u' := by
    obtain ⟨R, hR, qR⟩ := (finite_quadrant_union A (fun R hR => tileReg R (subA hR)) p r u).2.mp before
    have atP : quadrant P p r u := quadrant_sub (fun x hx => cover ▸
      Set.mem_iUnion₂.mpr ⟨R, subA hR, hx⟩) qR
    have nextP := (agree P (Finset.mem_insert_self _ _)).mp atP
    rw [← cover] at nextP
    obtain ⟨Q, hQ, qQ⟩ := (finite_quadrant_union tiles tileReg p r' u').2.mp nextP
    apply (finite_quadrant_union A (fun R hR => tileReg R (subA hR)) p r' u').2.mpr
    refine ⟨Q, ?_, qQ⟩
    by_contra absent
    have contact := adjacent_patch_contact (region_isClosed (tileReg R (subA hR)))
      (region_isClosed (tileReg Q hQ)) adj qR qQ
    rcases acrossCut R hR Q hQ absent contact with rK | qK
    · have also := (agree R (Finset.mem_insert_of_mem rK)).mp qR
      exact absent ((occupancy_unique tileReg apart (subA hR) hQ also qQ) ▸ hR)
    · have also := (agree Q (Finset.mem_insert_of_mem qK)).mpr qQ
      exact absent ((occupancy_unique tileReg apart (subA hR) hQ qR also) ▸ hR)
  have bound : sides D ≤ 2*(∑ R ∈ F, sides R)^2 := by
    apply corner_grid_bound_adjacent F commonRegion
    intro p r u r' u' adj agree
    exact ⟨transfer p r u r' u' adj agree,
      transfer p r' u' r u (adj.imp Eq.symm Eq.symm) (fun R hR => (agree R hR).symm)⟩
  exact bound.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left price 2))

end Lax610153Proofs
