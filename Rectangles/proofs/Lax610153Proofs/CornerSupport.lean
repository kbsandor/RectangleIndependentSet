import Lax610153Proofs.CornerProjection
import Lax610153Proofs.ComponentReflex
import Lax610153Proofs.RegularClip
import Mathlib.Data.Set.Card.Arithmetic

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.CellGrid
open scoped Classical

private def cellGap (f : ℤ → ℝ) (i : ℤ) (r : Bool) : ℝ :=
  if r then f (i+1) - f i else f i - f (i-1)

private theorem cellGap_pos {f : ℤ → ℝ} (hf : StrictMono f) (i : ℤ) (r : Bool) :
    0 < cellGap f i r := by
  cases r <;> exact sub_pos.mpr (hf (by omega))

private theorem cellGap_offset {f : ℤ → ℝ} {i : ℤ} {r : Bool} {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (cellGap f i r)) :
    offset (f i) t r ∈
      Set.Ioo (f (if r then i else i-1)) (f ((if r then i else i-1)+1)) := by
  obtain ⟨pos, room⟩ := ht
  cases r <;>
    simp only [cellGap, offset, Bool.false_eq_true, if_false, if_true,
      sub_add_cancel, Set.mem_Ioo] at room ⊢ <;> constructor <;> linarith

/-- Every sufficiently nearby point in an open quadrant is an interior
point of the region or belongs to its exterior, according to the quadrant
occupancy. -/
theorem quadrant_local {P : Region} (reg : IsRegion P) (p : Point) (r u : Bool) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo 0 δ, ∀ y ∈ Set.Ioo 0 δ,
      ((offset p.1 x r, offset p.2 y u) ∈ interior P ↔ quadrant P p r u) ∧
      ((offset p.1 x r, offset p.2 y u) ∈ P ↔ quadrant P p r u) := by
  obtain ⟨f,g,W,z,hf,hg,eqP,eqp⟩ := region_grid_point reg p
  rw [← eqP, ← eqp]
  let d := min (cellGap f z.1 r) (cellGap g z.2 u)
  refine ⟨d, lt_min (cellGap_pos hf z.1 r) (cellGap_pos hg z.2 u), ?_⟩
  intro x hx y hy
  let w : Point := (offset (node f g z).1 x r, offset (node f g z).2 y u)
  have inside : w ∈ interior (boxSet (square f g (incident z r u))) := by
    rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨cellGap_offset ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩,
      cellGap_offset ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩⟩
  have fromP : w ∈ mosaic f g W → quadrant (mosaic f g W) (node f g z) r u := by
    intro mem
    obtain ⟨j, hj, inBox⟩ := Set.mem_iUnion₂.mp mem
    have same := square_interior_unique hf hg inside inBox
    exact (cell_quadrant hf hg W z r u).mpr (same.symm ▸ hj)
  have toInterior : quadrant (mosaic f g W) (node f g z) r u → w ∈ interior (mosaic f g W) := by
    intro q
    have sub : boxSet (square f g (incident z r u)) ⊆ mosaic f g W :=
      fun _ h => Set.mem_iUnion₂.mpr ⟨_, (cell_quadrant hf hg W z r u).mp q, h⟩
    exact interior_mono sub inside
  exact ⟨⟨fun h => fromP (interior_subset h), toInterior⟩,
    ⟨fromP, fun h => interior_subset (toInterior h)⟩⟩

private theorem quadrant_of_local {P : Region} {p : Point} {r u : Bool} {C : Prop}
    {δ : ℝ} (pos : 0 < δ)
    (same : ∀ x ∈ Set.Ioo 0 δ, ∀ y ∈ Set.Ioo 0 δ,
      ((offset p.1 x r, offset p.2 y u) ∈ P ↔ C)) :
    quadrant P p r u ↔ C := by
  refine ⟨?_, fun h => ⟨δ,pos,fun x hx y hy => (same x hx y hy).mpr h⟩⟩
  rintro ⟨ε, hp, all⟩
  obtain ⟨t, ht, lt⟩ := exists_between (lt_min pos hp)
  have hd : t ∈ Set.Ioo 0 δ := ⟨ht, lt.trans_le (min_le_left _ _)⟩
  have he : t ∈ Set.Ioo 0 ε := ⟨ht, lt.trans_le (min_le_right _ _)⟩
  exact (same t hd t hd).mp (all t he t he)

private theorem quadrant_pair_local {P Q : Region} (hp : IsRegion P) (hq : IsRegion Q)
    (p : Point) (r u : Bool) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo 0 δ, ∀ y ∈ Set.Ioo 0 δ,
      let w := (offset p.1 x r, offset p.2 y u)
      ((w ∈ interior P ↔ quadrant P p r u) ∧ (w ∈ P ↔ quadrant P p r u)) ∧
      ((w ∈ interior Q ↔ quadrant Q p r u) ∧ (w ∈ Q ↔ quadrant Q p r u)) := by
  obtain ⟨d, dpos, nearP⟩ := quadrant_local hp p r u
  obtain ⟨e, epos, nearQ⟩ := quadrant_local hq p r u
  refine ⟨min d e, lt_min dpos epos, fun x hx y hy => ⟨?_,?_⟩⟩
  · exact nearP x ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩ y ⟨hy.1,hy.2.trans_le (min_le_left _ _)⟩
  · exact nearQ x ⟨hx.1,hx.2.trans_le (min_le_right _ _)⟩ y ⟨hy.1,hy.2.trans_le (min_le_right _ _)⟩

theorem quadrant_clip_iff {P Q : Region} (hp : IsRegion P) (hq : IsRegion Q)
    {p : Point} {r u : Bool} :
    quadrant (closure (interior (P ∩ Q))) p r u ↔ quadrant P p r u ∧ quadrant Q p r u := by
  obtain ⟨d, pos, eq⟩ := quadrant_pair_local hp hq p r u
  refine quadrant_of_local pos fun x hx y hy => ?_
  obtain ⟨sp,sq⟩ := eq x hx y hy
  constructor
  · intro loc
    have mem := closure_minimal interior_subset ((region_isClosed hp).inter (region_isClosed hq)) loc
    exact ⟨sp.2.mp mem.1, sq.2.mp mem.2⟩
  · rintro ⟨left,right⟩
    apply subset_closure
    rw [interior_inter]
    exact ⟨sp.1.mpr left, sq.1.mpr right⟩

theorem quadrant_slab_iff {P Q : Region} (hp : IsRegion P) (hq : IsRegion Q)
    {p : Point} {r u : Bool} :
    quadrant (closure (P \ Q)) p r u ↔ quadrant P p r u ∧ ¬ quadrant Q p r u := by
  obtain ⟨d, pos, eq⟩ := quadrant_pair_local hp hq p r u
  have apart : Disjoint (P \ Q) (interior Q) :=
    Set.disjoint_sdiff_left.mono_right interior_subset
  refine quadrant_of_local pos fun x hx y hy => ?_
  obtain ⟨sp,sq⟩ := eq x hx y hy
  constructor
  · intro loc
    exact ⟨sp.2.mp (closure_minimal Set.sdiff_subset (region_isClosed hp) loc),
      fun inQ => Set.disjoint_left.mp (apart.closure_left isOpen_interior) loc (sq.1.mpr inQ)⟩
  · rintro ⟨left,outside⟩
    exact subset_closure ⟨sp.2.mpr left, fun inQ => outside (sq.2.mp inQ)⟩

theorem quadrant_union_iff {P Q : Region} (hp : IsRegion P) (hq : IsRegion Q)
    {p : Point} {r u : Bool} :
    quadrant (P ∪ Q) p r u ↔ quadrant P p r u ∨ quadrant Q p r u := by
  obtain ⟨d, pos, eq⟩ := quadrant_pair_local hp hq p r u
  refine quadrant_of_local pos fun x hx y hy => ?_
  obtain ⟨sp,sq⟩ := eq x hx y hy
  exact or_congr sp.2 sq.2

private theorem quadrant_family_inner {ι : Type*} (F : Finset ι) (R : ι → Region)
    (reg : ∀ i ∈ F, IsRegion (R i)) {p : Point} {r u : Bool}
    (occ : ∀ i ∈ F, quadrant (R i) p r u) :
    quadrant (interior (⋂ i ∈ F, R i)) p r u := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i F hi ih =>
    obtain ⟨d, dpos, here⟩ := quadrant_local (reg i (Finset.mem_insert_self _ _)) p r u
    obtain ⟨e, epos, there⟩ := ih (fun j hj => reg j (Finset.mem_insert_of_mem hj))
      (fun j hj => occ j (Finset.mem_insert_of_mem hj))
    rw [Finset.set_biInter_insert, interior_inter]
    refine ⟨min d e, lt_min dpos epos, fun x hx y hy => ⟨?_,?_⟩⟩
    · exact (here x ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
        y ⟨hy.1,hy.2.trans_le (min_le_left _ _)⟩).1.mpr (occ i (Finset.mem_insert_self _ _))
    · exact there x ⟨hx.1,hx.2.trans_le (min_le_right _ _)⟩
        y ⟨hy.1,hy.2.trans_le (min_le_right _ _)⟩

theorem quadrant_clip_family_iff {ι : Type*} (F : Finset ι) (R : ι → Region)
    (reg : ∀ i ∈ F, IsRegion (R i)) {p : Point} {r u : Bool} :
    quadrant (closure (interior (⋂ i ∈ F, R i))) p r u ↔
      ∀ i ∈ F, quadrant (R i) p r u := by
  refine ⟨?_, fun all => quadrant_sub subset_closure (quadrant_family_inner F R reg all)⟩
  intro q i hi
  exact quadrant_sub (closure_minimal
    (fun _ h => Set.mem_iInter₂.mp (interior_subset h) i hi) (region_isClosed (reg i hi))) q

private theorem corner_varies {P : Region} {z : Point × Bool} (hz : z ∈ corners P) :
    (∃ u, ¬ (quadrant P z.1 true u ↔ quadrant P z.1 false u)) ∧
    (∃ r, ¬ (quadrant P z.1 r true ↔ quadrant P z.1 r false)) := by
  constructor
  · by_contra no
    have same (u : Bool) : quadrant P z.1 true u ↔ quadrant P z.1 false u := by
      by_contra diff
      exact no ⟨u,diff⟩
    simp only [corners, Set.mem_ofPred_eq] at hz
    rw [propext (same true), propext (same false)] at hz
    tauto
  · by_contra no
    have same (r : Bool) : quadrant P z.1 r true ↔ quadrant P z.1 r false := by
      by_contra diff
      exact no ⟨r,diff⟩
    simp only [corners, Set.mem_ofPred_eq] at hz
    rw [propext (same true), propext (same false)] at hz
    tauto

/-- If an operation preserves local quadrant agreements common to all
inputs, its corners lie on the grid of the actual input corner coordinates. -/
theorem corner_grid_bound {ι : Type*} (F : Finset ι) (R : ι → Region)
    (reg : ∀ i ∈ F, IsRegion (R i)) {P : Region}
    (preserves : ∀ (p : Point) (r u r' u' : Bool),
      (∀ i ∈ F, quadrant (R i) p r u ↔ quadrant (R i) p r' u') →
      (quadrant P p r u ↔ quadrant P p r' u')) :
    sides P ≤ 2*(∑ i ∈ F, sides (R i))^2 := by
  let C := ⋃ i ∈ F, corners (R i)
  let X := (fun z : Point × Bool => z.1.1) '' C
  let Y := (fun z : Point × Bool => z.1.2) '' C
  have finite : C.Finite :=
    F.finite_toSet.biUnion fun i hi => corners_finite (reg i hi)
  have count : C.ncard ≤ ∑ i ∈ F, sides (R i) := F.set_ncard_biUnion_le _
  have xcount : X.ncard ≤ ∑ i ∈ F, sides (R i) := (Set.ncard_image_le finite).trans count
  have ycount : Y.ncard ≤ ∑ i ∈ F, sides (R i) := (Set.ncard_image_le finite).trans count
  let G := (X ×ˢ Y) ×ˢ (Set.univ : Set Bool)
  have finiteG : G.Finite := ((finite.image _).prod (finite.image _)).prod Set.finite_univ
  have grid : corners P ⊆ G := by
    intro z hz
    obtain ⟨⟨u, across⟩, ⟨r, upwards⟩⟩ := corner_varies hz
    refine ⟨⟨?_,?_⟩, Set.mem_univ _⟩
    · by_contra missing
      apply across
      apply preserves
      intro i hi
      by_contra diff
      obtain ⟨w, hw, eq⟩ := (corner_projection (reg i hi) z.1).1 ⟨u,diff⟩
      exact missing ⟨w, Set.mem_iUnion₂.mpr ⟨i,hi,hw⟩, eq⟩
    · by_contra missing
      apply upwards
      apply preserves
      intro i hi
      by_contra diff
      obtain ⟨w, hw, eq⟩ := (corner_projection (reg i hi) z.1).2 ⟨r,diff⟩
      exact missing ⟨w, Set.mem_iUnion₂.mpr ⟨i,hi,hw⟩, eq⟩
  calc
    sides P ≤ G.ncard := Set.ncard_le_ncard grid finiteG
    _ = X.ncard * Y.ncard * 2 := by simp [G, Set.ncard_prod]
    _ ≤ (∑ i ∈ F, sides (R i)) * (∑ i ∈ F, sides (R i)) * 2 :=
      Nat.mul_le_mul_right 2 (Nat.mul_le_mul xcount ycount)
    _ = 2*(∑ i ∈ F, sides (R i))^2 := by ring

private theorem pair_grid_bound {P Q D : Region} (hp : IsRegion P) (hq : IsRegion Q)
    (preserves : ∀ (p : Point) (r u r' u' : Bool),
      (quadrant P p r u ↔ quadrant P p r' u') →
      (quadrant Q p r u ↔ quadrant Q p r' u') →
      (quadrant D p r u ↔ quadrant D p r' u')) :
    sides D ≤ 2*(sides P + sides Q)^2 := by
  let F : Finset Bool := {false,true}
  let R (b : Bool) := if b then Q else P
  have reg (b : Bool) (_ : b ∈ F) : IsRegion (R b) := by
    cases b
    · exact hp
    · exact hq
  have bound : sides D ≤ 2*(∑ b ∈ F, sides (R b))^2 :=
    corner_grid_bound F R reg (fun p r u r' u' h => preserves p r u r' u'
      (h false (by simp [F])) (h true (by simp [F])))
  simpa [F,R] using bound

theorem clip_sides {P Q : Region} (p : IsRegion P) (q : IsRegion Q) :
    sides (closure (interior (P ∩ Q))) ≤ 2*(sides P + sides Q)^2 :=
  pair_grid_bound p q (fun _ _ _ _ _ hP hQ =>
    (quadrant_clip_iff p q).trans ((and_congr hP hQ).trans (quadrant_clip_iff p q).symm))

theorem slab_sides {P Q : Region} (p : IsRegion P) (q : IsRegion Q) :
    sides (closure (P \ Q)) ≤ 2*(sides P + sides Q)^2 :=
  pair_grid_bound p q (fun _ _ _ _ _ hP hQ =>
    (quadrant_slab_iff p q).trans ((and_congr hP (not_congr hQ)).trans (quadrant_slab_iff p q).symm))

theorem union_sides {P Q : Region} (p : IsRegion P) (q : IsRegion Q) :
    sides (P ∪ Q) ≤ 2*(sides P + sides Q)^2 :=
  pair_grid_bound p q (fun _ _ _ _ _ hP hQ =>
    (quadrant_union_iff p q).trans ((or_congr hP hQ).trans (quadrant_union_iff p q).symm))

theorem clip_family_sides {ι : Type*} (F : Finset ι) (R : ι → Region)
    (reg : ∀ i ∈ F, IsRegion (R i)) :
    sides (closure (interior (⋂ i ∈ F, R i))) ≤ 2*(∑ i ∈ F, sides (R i))^2 :=
  corner_grid_bound F R reg (fun _ _ _ _ _ h =>
    (quadrant_clip_family_iff F R reg).trans
      ((forall₂_congr h).trans (quadrant_clip_family_iff F R reg).symm))

end Lax610153Proofs
