import Lax610153Proofs.ComponentPieces
import Lax610153Proofs.CorrectionCost

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid

private theorem frame_region {B : Box ℝ} (sz : proper B) : IsRegion (boxSet B) := by
  simpa using finite_boxes ({B} : Finset (Box ℝ)) id (by simpa using sz)

private theorem quadrant_cross {B : Box ℝ} {p : Point} {r u a b : Bool}
    (h : quadrant (boxSet B) p r u) (k : quadrant (boxSet B) p a b) :
    quadrant (boxSet B) p r b := by
  obtain ⟨d, hd, takeX⟩ := h
  obtain ⟨e, he, takeY⟩ := k
  refine ⟨min d e, lt_min hd he, fun x hx y hy => ⟨?_,?_⟩⟩
  · have x' : x ∈ Set.Ioo 0 d := ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
    exact (takeX x x' x x').1
  · have y' : y ∈ Set.Ioo 0 e := ⟨hy.1,hy.2.trans_le (min_le_right _ _)⟩
    exact (takeY y y' y y').2

private def turnPattern (a b c d : Prop) (t : Bool) : Prop :=
  (t = false ∧ ¬ ((a ↔ d) ↔ (b ↔ c))) ∨
    ((a ↔ d) ∧ (b ↔ c) ∧ ¬ (a ↔ b))

set_option synthInstance.maxSize 2048 in
private theorem complement_pattern :
    ∀ a b c d w x y z t : Bool,
      ((a = true ∧ d = true) ↔ (b = true ∧ c = true)) →
      (w = true → a = true) → (x = true → b = true) →
      (y = true → c = true) → (z = true → d = true) →
      turnPattern (a = true ∧ ¬ w = true) (b = true ∧ ¬ x = true)
        (c = true ∧ ¬ y = true) (d = true ∧ ¬ z = true) t →
      turnPattern (w = true) (x = true) (y = true) (z = true) t ∨
        turnPattern (a = true) (b = true) (c = true) (d = true) t := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> unfold turnPattern <;> decide

open scoped Classical

private theorem complement_corners {B : Box ℝ} {P : Region} (p : IsRegion P)
    (sub : P ⊆ boxSet B) (sz : proper B) :
    corners (closure (boxSet B \ P)) ⊆ corners P ∪ corners (boxSet B) := by
  intro ⟨z,b⟩ hz
  have cross : (quadrant (boxSet B) z true true ∧ quadrant (boxSet B) z false false) ↔
      (quadrant (boxSet B) z true false ∧ quadrant (boxSet B) z false true) := by
    constructor <;> rintro ⟨h,k⟩ <;> exact ⟨quadrant_cross h k, quadrant_cross k h⟩
  have within (r u : Bool) := @quadrant_sub P (boxSet B) z r u sub
  have tt := within true true
  have tf := within true false
  have ft := within false true
  have ff := within false false
  simp only [corners, Set.mem_ofPred_eq, Set.mem_union, quadrant_slab_iff (frame_region sz) p] at hz ⊢
  let Bq := fun r u => decide (quadrant (boxSet B) z r u)
  let Pq := fun r u => decide (quadrant P z r u)
  have rule := complement_pattern (Bq true true) (Bq false true)
    (Bq true false) (Bq false false) (Pq true true) (Pq false true)
    (Pq true false) (Pq false false) b
  simp only [Bq, Pq, decide_eq_true_eq, turnPattern] at rule
  exact rule (cross.trans and_comm) tt ft tf ff hz

/-- The regularized frame complement adds at most the frame's corner
incidences to those already available on the clipping region. -/
theorem complement_sides {B : Box ℝ} {P : Region} (p : IsRegion P)
    (sub : P ⊆ boxSet B) (sz : proper B) :
    sides (closure (boxSet B \ P)) ≤ sides P + 8 := by
  let C := corners P
  let D := corners (boxSet B)
  have fin := (corners_finite p).union (corners_finite (frame_region sz))
  calc
    sides (closure (boxSet B \ P)) ≤ (C ∪ D).ncard :=
      Set.ncard_le_ncard (complement_corners p sub sz) fin
    _ ≤ sides P + sides (boxSet B) := Set.ncard_union_le _ _
    _ ≤ sides P + 8 := Nat.add_le_add_left (box_sides_le_eight B) _

/-- The frame is covered by the current region and its closed complement,
with disjoint interiors. -/
theorem complement_cover {B : Box ℝ} {P : Region}
    (sub : P ⊆ boxSet B) (sz : proper B) :
    P ∪ closure (boxSet B \ P) = boxSet B ∧
      Disjoint (interior P) (interior (closure (boxSet B \ P))) := by
  refine ⟨?_,?_⟩
  · apply Set.Subset.antisymm (Set.union_subset sub
      (closure_minimal Set.sdiff_subset (region_isClosed (frame_region sz))))
    intro x hx
    by_cases h : x ∈ P
    · exact Or.inl h
    · exact Or.inr (subset_closure ⟨hx,h⟩)
  have sep : Disjoint (boxSet B \ P) (interior P) :=
    Set.disjoint_sdiff_left.mono_right interior_subset
  exact (sep.closure_left isOpen_interior).symm.mono_right interior_subset

private theorem lowest_quadrant {T : Region} (reg : IsRegion T) (ne : T.Nonempty) :
    ∃ p : Point, quadrant T p true true ∧ ∀ y ∈ T, p.1 + p.2 ≤ y.1 + y.2 := by
  obtain ⟨n,H,size,eq⟩ := reg
  obtain ⟨w,hw⟩ := ne
  rw [eq] at hw
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hw
  let score (i : Fin n) := (H i).x.lo + (H i).y.lo
  obtain ⟨i,_,lowest⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) score
    ⟨j,Finset.mem_univ _⟩
  let p : Point := ((H i).x.lo,(H i).y.lo)
  refine ⟨p, ?_, ?_⟩
  · let d := min ((H i).x.hi - (H i).x.lo) ((H i).y.hi - (H i).y.lo)
    refine ⟨d, lt_min (sub_pos.mpr (size i).1) (sub_pos.mpr (size i).2), ?_⟩
    intro x hx y hy
    rw [eq]
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change (p.1+x,p.2+y) ∈ boxSet (H i)
    have dx := hx.2.trans_le (min_le_left ((H i).x.hi - (H i).x.lo) _)
    have dy := hy.2.trans_le (min_le_right _ ((H i).y.hi - (H i).y.lo))
    exact ⟨⟨le_add_of_nonneg_right hx.1.le, by dsimp [p]; linarith⟩,
      ⟨le_add_of_nonneg_right hy.1.le, by dsimp [p]; linarith⟩⟩
  intro z hz
  rw [eq] at hz
  obtain ⟨j,hz⟩ := Set.mem_iUnion.mp hz
  exact (lowest j (Finset.mem_univ _)).trans (add_le_add hz.1.1 hz.2.1)

private theorem lowest_adjacent {S : Region} {x p : Point} (closed : IsClosed S)
    (quad : quadrant (component S x) p true true)
    (low : ∀ z ∈ component S x, p.1 + p.2 ≤ z.1 + z.2) {r u : Bool} (ne : r ≠ u) :
    ¬ quadrant S p r u := by
  intro adjacent
  obtain ⟨a, ha, northEast⟩ := closed_sector (isClosed_closure :
    IsClosed (component S x)) quad
  obtain ⟨b, hb, other⟩ := closed_sector closed adjacent
  let d := min a b
  have pos : 0 < d := lt_min ha hb
  have neBox (y : ℝ) (hy : y ∈ Set.Icc 0 d) (z : ℝ) (hz : z ∈ Set.Icc 0 d) :
      (p.1+y,p.2+z) ∈ component S x :=
    northEast y ⟨hy.1,hy.2.trans (min_le_left a b)⟩ z ⟨hz.1,hz.2.trans (min_le_left a b)⟩
  have otherBox (y : ℝ) (hy : y ∈ Set.Icc 0 d) (z : ℝ) (hz : z ∈ Set.Icc 0 d) :
      (offset p.1 y r,offset p.2 z u) ∈ S :=
    other y ⟨hy.1,hy.2.trans (min_le_right a b)⟩ z ⟨hz.1,hz.2.trans (min_le_right a b)⟩
  let K : Box ℝ := ⟨⟨if r then p.1 else p.1-d,p.1+d⟩,
    ⟨if u then p.2 else p.2-d,p.2+d⟩⟩
  have size : proper K := by
    constructor <;> dsimp [K] <;> split <;> linarith
  have forward {c z : ℝ} (l : c ≤ z) (h : z ≤ c+d) : z-c ∈ Set.Icc 0 d :=
    ⟨sub_nonneg.mpr l, by linarith⟩
  have backward {c z : ℝ} (l : c-d ≤ z) (h : z ≤ c) : c-z ∈ Set.Icc 0 d :=
    ⟨sub_nonneg.mpr h, sub_le_comm.mp l⟩
  have sub : boxSet K ⊆ S := by
    rintro ⟨s,t⟩ ⟨hs,ht⟩
    cases r <;> cases u
    · exact (ne rfl).elim
    · change s ∈ Set.Icc (p.1-d) (p.1+d) at hs
      change t ∈ Set.Icc p.2 (p.2+d) at ht
      rcases le_total p.1 s with left | right
      · exact component_sub closed x (by
          simpa using neBox (s-p.1) (forward left hs.2) (t-p.2) (forward ht.1 ht.2))
      · simpa [offset] using otherBox (p.1-s) (backward hs.1 right) (t-p.2) (forward ht.1 ht.2)
    · change s ∈ Set.Icc p.1 (p.1+d) at hs
      change t ∈ Set.Icc (p.2-d) (p.2+d) at ht
      rcases le_total p.2 t with left | right
      · exact component_sub closed x (by
          simpa using neBox (s-p.1) (forward hs.1 hs.2) (t-p.2) (forward left ht.2))
      · simpa [offset] using otherBox (s-p.1) (forward hs.1 hs.2) (p.2-t) (backward ht.1 right)
    · exact (ne rfl).elim
  let meet : Point := (p.1 + if r then d/2 else 0, p.2 + if u then d/2 else 0)
  have meetC : meet ∈ component S x := by
    apply neBox <;> split <;> constructor <;> linarith
  have meetK : meet ∈ interior (boxSet K) := by
    rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
    cases r <;> cases u <;> simp only [K,meet,if_true,if_false,Bool.false_eq_true,Set.mem_prod,Set.mem_Ioo]
    · exact (ne rfl).elim
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact (ne rfl).elim
  have meetComp := component_mem (interior_mono sub meetK) meetC
  have entire := component_box size sub meetComp (interior_subset meetK)
  let z : Point := (p.1 + if r then d/4 else -(d/2), p.2 + if u then d/4 else -(d/2))
  have zK : z ∈ interior (boxSet K) := by
    rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
    cases r <;> cases u <;> simp only [K,z,if_true,if_false,Bool.false_eq_true,Set.mem_prod,Set.mem_Ioo]
    · exact (ne rfl).elim
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact (ne rfl).elim
  have bound := low z (subset_closure (entire zK))
  cases r <;> cases u <;> simp only [z,if_true,if_false,Bool.false_eq_true] at bound
  · exact (ne rfl).elim
  · linarith
  · linarith
  · exact (ne rfl).elim

private theorem lowest_corner {S : Region} {x : Point} (reg : IsRegion S)
    (hx : x ∈ interior S) :
    ∃ p : Point, (p,false) ∈ corners S ∧ quadrant (component S x) p true true := by
  have ne : (component S x).Nonempty := ⟨x, subset_closure (mem_connectedComponentIn hx)⟩
  obtain ⟨p,quad,low⟩ := lowest_quadrant (component_region reg x) ne
  have closed := region_isClosed reg
  have q := quadrant_sub (component_sub closed x) quad
  have noNW := lowest_adjacent closed quad low (show false ≠ true from Bool.noConfusion)
  have noSE := lowest_adjacent closed quad low (show true ≠ false from Bool.noConfusion)
  refine ⟨p, ?_, quad⟩
  simp only [corners, Set.mem_ofPred_eq]
  tauto

private theorem partition_corner_charge {S : Region} (reg : IsRegion S) (V : Finset Region)
    (mem : ∀ T, T ∈ V ↔ ∃ x ∈ interior S, component S x = T)
    (apart : (V : Set Region).PairwiseDisjoint interior) : V.card ≤ sides S := by
  have origin (T : Region) (ht : T ∈ V) :
      ∃ p : Point, (p,false) ∈ corners S ∧ IsRegion T ∧ quadrant T p true true := by
    obtain ⟨x,hx,rfl⟩ := (mem T).mp ht
    obtain ⟨p,hp,q⟩ := lowest_corner reg hx
    exact ⟨p,hp,component_region reg x,q⟩
  choose! pick atCorner shape quad using origin
  let point (T : Region) : Point × Bool := (pick T,false)
  have maps : Set.MapsTo point (V : Set Region) (corners S) := atCorner
  have inj : Set.InjOn point (V : Set Region) := by
    intro T ht U hu eq
    by_contra ne
    have same : pick T = pick U := congrArg Prod.fst eq
    have qt := quad T ht
    have qu := quad U hu
    rw [← same] at qu
    obtain ⟨a, ha, tn⟩ := quadrant_local (shape T ht) (pick T) true true
    obtain ⟨b, hb, un⟩ := quadrant_local (shape U hu) (pick T) true true
    obtain ⟨c, hc, le⟩ := exists_between (lt_min ha hb)
    have lc : c ∈ Set.Ioo 0 a := ⟨hc, le.trans_le (min_le_left _ _)⟩
    have rc : c ∈ Set.Ioo 0 b := ⟨hc, le.trans_le (min_le_right _ _)⟩
    exact Set.disjoint_left.mp (apart ht hu ne)
      ((tn c lc c lc).1.mpr qt) ((un c rc c rc).1.mpr qu)
  simpa only [Set.ncard_coe_finset, sides] using
    Set.ncard_le_ncard_of_injOn point maps inj (corners_finite reg)

private theorem component_sides_le {S : Region} (reg : IsRegion S) (x : Point) :
    sides (component S x) ≤ 2 * sides S + 4 := by
  have maps : Set.MapsTo (fun z : Point => (z,false)) {z | reflexAt (component S x) z}
      (corners S) := fun _ h => reflexAt_corner (component_reflex (region_isClosed reg) h)
  have inj : Function.Injective (fun z : Point => (z,false)) :=
    fun _ _ eq => congrArg Prod.fst eq
  have le := Set.ncard_le_ncard_of_injOn _ maps inj.injOn (corners_finite reg)
  exact (component_turn_bound reg x).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 4)

/-- The closed complement is a finite tiling by closures of open
components. Each component uses one of the complement's corner
incidences and has linear boundary complexity. -/
theorem complement_tiles {B : Box ℝ} {P : Region} (p : IsRegion P)
    (sub : P ⊆ boxSet B) (sz : proper B) :
    let R := closure (boxSet B \ P)
    ∃ V : Finset Region,
      (∀ T, T ∈ V ↔ ∃ x ∈ interior R, component R x = T) ∧
      (⋃ T ∈ V, T) = R ∧ (V : Set Region).PairwiseDisjoint interior ∧
      V.card ≤ sides P + 8 ∧
      ∀ T ∈ V, IsRegion T ∧ IsConnected (interior T) ∧ sides T ≤ 2 * (sides P + 8) + 4 := by
  let R := closure (boxSet B \ P)
  have reg : IsRegion R := region_slab (frame_region sz) p
  obtain ⟨V,mem,cover,apart,shape⟩ := component_partition reg
  have bound := complement_sides p sub sz
  refine ⟨V,mem,cover,apart,(partition_corner_charge reg V mem apart).trans bound,?_⟩
  intro T ht
  have form := shape T ht
  obtain ⟨x,hx,rfl⟩ := (mem T).mp ht
  exact ⟨form.1,⟨form.2.1,form.2.2⟩,(component_sides_le reg x).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 bound) 4)⟩

end Lax610153Proofs
