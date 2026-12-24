import Lax610153Proofs.GroupEdge
import Lax610153Proofs.StripTileSweep
import Lax610153Proofs.StripTile
import Lax610153Proofs.CorrectionCost

/-!
# One supporting grid for group prefixes and slabs
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.CellGrid
open Lax610153.Groups Lax610153.Predecessor Lax610153.WholeStrips
open Lax610153.Panels Lax610153.StripSchedule
open Lax610153.Versions (Record base)
open scoped Classical

private def fromBoxes (T : Region) (F : Finset Cell) : Prop :=
  (∀ C ∈ F, proper C) ∧ T = ⋃ C ∈ F, boxSet C

private theorem fromBoxes.region {T : Region} {F : Finset Cell} (h : fromBoxes T F) : IsRegion T := by
  rw [h.2]
  exact finite_boxes F id h.1

private theorem fromBoxes.agree {T : Region} {F : Finset Cell} (h : fromBoxes T F)
    {p : Point} {r u r' u' : Bool}
    (agree : ∀ C ∈ F, quadrant (boxSet C) p r u ↔ quadrant (boxSet C) p r' u') :
    quadrant T p r u ↔ quadrant T p r' u' := by
  rw [h.2]
  change quadrant (⋃ C ∈ F, boxSet (id C)) p r u ↔ quadrant (⋃ C ∈ F, boxSet (id C)) p r' u'
  rw [quadrant_boxes_iff F id h.1, quadrant_boxes_iff F id h.1]
  exact ⟨fun ⟨C, hC, hit⟩ => ⟨C, hC, (agree C hC).mp hit⟩,
    fun ⟨C, hC, hit⟩ => ⟨C, hC, (agree C hC).mpr hit⟩⟩

private theorem area_boxes {T : Region} {n : ℕ}
    (h : ∃ F : Set Cell, F.Finite ∧ F.ncard ≤ n ∧ (∀ C ∈ F, proper C) ∧ T = area F) :
    ∃ F : Finset Cell, F.card ≤ n ∧ fromBoxes T F := by
  obtain ⟨F, fin, count, properF, eq⟩ := h
  refine ⟨fin.toFinset, (Set.ncard_eq_toFinset_card F fin).symm.le.trans count,
    (fun C hC => properF C (fin.mem_toFinset.mp hC)), ?_⟩
  rw [eq]
  ext p
  simp only [area, Set.mem_iUnion₂, Set.Finite.mem_toFinset]

private theorem component_subfamily {T : Region} {F : Finset Cell}
    (input : fromBoxes T F) (x : Point) :
    ∃ W ⊆ F, fromBoxes (component T x) W := by
  let U := connectedComponentIn (interior T) x
  let W := F.filter (fun C => (U ∩ boxSet C).Nonempty)
  have sub : W ⊆ F := Finset.filter_subset _ _
  have properW (C : Cell) (hC : C ∈ W) := input.1 C (sub hC)
  have boxSub (C : Cell) (hC : C ∈ F) : boxSet C ⊆ T := by
    rw [input.2]
    exact fun _ h => Set.mem_iUnion₂.mpr ⟨C, hC, h⟩
  refine ⟨W, sub, properW, ?_⟩
  apply Set.Subset.antisymm (closure_minimal ?_ (region_isClosed (finite_boxes W id properW))) ?_
  · intro p hp
    have inside := interior_subset (connectedComponentIn_subset _ _ hp)
    rw [input.2] at inside
    obtain ⟨C, hC, hit⟩ := Set.mem_iUnion₂.mp inside
    exact Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, p, hp, hit⟩, hit⟩
  · intro p hp
    obtain ⟨C, hC, hit⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨q, hq, inC⟩ := (Finset.mem_filter.mp hC).2
    have regular := box_regular (properW C hC)
    exact closure_mono (component_box (properW C hC) (boxSub C (sub hC)) hq inC)
      (regular.symm ▸ hit)

variable {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s}
variable {X : Sheet m s} {v : Fin m}

private theorem actual_tile_boxes (hs : 0 < s) (h : presents r X)
    {T : Region} (tile : ∃ i ∈ members X v, ∃ x ∈ interior (zone A i),
      component (zone A i) x = T) :
    ∃ F : Finset Cell, F.card ≤ 2 * (base s)^m ∧ fromBoxes T F := by
  obtain ⟨i, hi, x, _, rfl⟩ := tile
  obtain ⟨G, count, boxes⟩ := area_boxes (sweep_boxes r (whole_state h hi) (whole_intervals h hi))
  obtain ⟨F, sub, form⟩ := component_subfamily boxes x
  exact ⟨F, (Finset.card_le_card sub).trans (count.trans
    (Nat.mul_le_mul_left 2 (strip_intervals hs h hi).1)), form⟩

private theorem actual_portion_boxes (hs : 0 < s) (h : presents r X)
    {i : Index s} (hi : i ∈ members X v) (t : ℝ) :
    ∃ F : Finset Cell, F.card ≤ 2 * ((s+1)*(base s)^m) ∧ fromBoxes (portion A i t) F :=
  area_boxes (sweep_boxes r (prefix_state h hi t) ((strip_intervals hs h hi).2 t))

private theorem group_boxes {V : Finset Region} {n : ℕ}
    (tiles : ∀ T ∈ V, ∃ F : Finset Cell, F.card ≤ n ∧ fromBoxes T F) :
    ∃ F : Finset Cell, F.card ≤ V.card * n ∧ (∀ C ∈ F, proper C) ∧
      ∀ W ⊆ V, ∃ G ⊆ F, fromBoxes (tileUnion W) G := by
  have existsBoxes (T : Region) : ∃ F : Finset Cell, T ∈ V → F.card ≤ n ∧ fromBoxes T F := by
    by_cases ht : T ∈ V
    · obtain ⟨F, hF⟩ := tiles T ht
      exact ⟨F, fun _ => hF⟩
    · exact ⟨∅, fun hit => (ht hit).elim⟩
  choose boxes prop using existsBoxes
  let F := V.biUnion boxes
  have count : F.card ≤ V.card * n := by
    calc
      _ ≤ ∑ T ∈ V, (boxes T).card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ V, n := Finset.sum_le_sum (fun T hT => (prop T hT).1)
      _ = _ := by simp
  have properF (C : Cell) (hC : C ∈ F) : proper C := by
    obtain ⟨T, hT, hit⟩ := Finset.mem_biUnion.mp hC
    exact (prop T hT).2.1 C hit
  refine ⟨F, count, properF, fun W sub => ?_⟩
  let G := W.biUnion boxes
  have subG : G ⊆ F := by
    intro C hC
    obtain ⟨T, hT, hit⟩ := Finset.mem_biUnion.mp hC
    exact Finset.mem_biUnion.mpr ⟨T, sub hT, hit⟩
  refine ⟨G, subG, fun C hC => properF C (subG hC), ?_⟩
  ext p
  simp only [tileUnion, Set.mem_iUnion₂]
  constructor
  · rintro ⟨T, hT, h⟩
    rw [(prop T (sub hT)).2.2] at h
    obtain ⟨C, hC, hp⟩ := Set.mem_iUnion₂.mp h
    exact ⟨C, Finset.mem_biUnion.mpr ⟨T, hT, hC⟩, hp⟩
  · rintro ⟨C, hC, hp⟩
    obtain ⟨T, hT, hit⟩ := Finset.mem_biUnion.mp hC
    refine ⟨T, hT, ?_⟩
    rw [(prop T (sub hT)).2.2]
    exact Set.mem_iUnion₂.mpr ⟨C, hit, hp⟩

private theorem tilePrefix_region {U : Finset Region} {T P : Region}
    (regU : IsRegion (tileUnion U)) (regT : IsRegion T) (regP : IsRegion P) :
    IsRegion (stripGroupPrefix U T P) := by
  change IsRegion (tileUnion U ∪ closure (interior T ∩ interior P))
  rw [← interior_inter]
  exact region_union regU (clip_region regT regP)

private theorem tilePrefix_agree {U : Finset Region} {T P : Region}
    (regU : IsRegion (tileUnion U)) (regT : IsRegion T) (regP : IsRegion P)
    {p : Point} {r u r' u' : Bool}
    (agreeU : quadrant (tileUnion U) p r u ↔ quadrant (tileUnion U) p r' u')
    (agreeT : quadrant T p r u ↔ quadrant T p r' u')
    (agreeP : quadrant P p r u ↔ quadrant P p r' u') :
    quadrant (stripGroupPrefix U T P) p r u ↔ quadrant (stripGroupPrefix U T P) p r' u' := by
  change quadrant (tileUnion U ∪ closure (interior T ∩ interior P)) p r u ↔
    quadrant (tileUnion U ∪ closure (interior T ∩ interior P)) p r' u'
  rw [← interior_inter, quadrant_union_iff regU (clip_region regT regP),
    quadrant_union_iff regU (clip_region regT regP),
    quadrant_clip_iff regT regP, quadrant_clip_iff regT regP]
  exact or_congr agreeU (and_congr agreeT agreeP)

private theorem group_grid_bound (F : Finset Cell) (properF : ∀ C ∈ F, proper C)
    {P : Region} (preserves : ∀ (p : Point) (r u r' u' : Bool),
      (∀ C ∈ F, quadrant (boxSet C) p r u ↔ quadrant (boxSet C) p r' u') →
      (quadrant P p r u ↔ quadrant P p r' u')) :
    sides P ≤ 128 * F.card^2 := by
  have one (C : Cell) (hC : C ∈ F) : IsRegion (boxSet C) := by
    refine ⟨1, fun _ => C, fun _ => properF C hC, ?_⟩
    rw [Set.iUnion_const]
  calc
    _ ≤ 2*(∑ C ∈ F, sides (boxSet C))^2 := corner_grid_bound F boxSet one preserves
    _ ≤ 2*(F.card*8)^2 := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left _ 2
      calc
        _ ≤ ∑ _C ∈ F, 8 := Finset.sum_le_sum fun C _ => box_sides_le_eight C
        _ = _ := by simp
    _ = _ := by ring

private theorem regular_difference {P Q : Region} (p : IsRegion P) (q : IsRegion Q) :
    IsRegion (closure (Q \ P)) := by
  obtain ⟨n, F, _, feq⟩ := p
  obtain ⟨m, G, propG, geq⟩ := q
  have eq {k : ℕ} (F : Fin k → Cell) : (⋃ i, boxSet (F i)) = area (Set.range F) := by
    ext z
    constructor
    · rintro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion₂.mpr ⟨F i, Set.mem_range_self i, hi⟩
    · rintro hz
      obtain ⟨C, ⟨i, rfl⟩, hi⟩ := Set.mem_iUnion₂.mp hz
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
  rw [feq, eq F, geq, eq G]
  exact (rectangle_difference_complexity _ _ (Set.finite_range F) (Set.finite_range G)
    (fun C ⟨i, hi⟩ => hi ▸ propG i)).1

/-- A whole group has one supporting grid whose size is quadratic in the
total row budget of its tiles. -/
theorem strip_group_sides (hs : 0 < s) (h : presents r X) (V : Finset Region)
    (actual : ∀ T ∈ V, ∃ i ∈ members X v, ∃ x ∈ interior (zone A i),
      component (zone A i) x = T) :
    IsRegion (tileUnion V) ∧ sides (tileUnion V) ≤ 512 * (V.card * (base s)^m)^2 := by
  obtain ⟨F, count, properF, supports⟩ :=
    group_boxes (fun T hT => actual_tile_boxes hs h (actual T hT))
  obtain ⟨G, subG, data⟩ := supports V (fun _ hT => hT)
  refine ⟨data.region, (group_grid_bound F properF (fun _ _ _ _ _ agree =>
    data.agree (fun C hC => agree C (subG hC)))).trans ?_⟩
  calc
    _ ≤ 128*(V.card * (2*(base s)^m))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left count _)
    _ = _ := by ring

/-- A prefix consists of the finished tiles and the regularized restriction of
the active strip portion. Only the original boxes of the group and that
portion supply supporting lines. -/
theorem strip_group_prefix_sides (hs : 0 < s) (h : presents r X)
    {V U : Finset Region} (sub : U ⊆ V)
    (actual : ∀ T ∈ V, ∃ i ∈ members X v, ∃ x ∈ interior (zone A i),
      component (zone A i) x = T)
    {i : Index s} (hi : i ∈ members X v) {T : Region} (hT : T ∈ V) (t : ℝ) :
    IsRegion (stripGroupPrefix U T (portion A i t)) ∧
    sides (stripGroupPrefix U T (portion A i t)) ≤
      512 * ((V.card + s+1) * (base s)^m)^2 := by
  obtain ⟨F, count, properF, supports⟩ :=
    group_boxes (fun T hT => actual_tile_boxes hs h (actual T hT))
  obtain ⟨G, subG, wholeData⟩ := supports U sub
  obtain ⟨H, subH, tileData⟩ := supports {T} (Finset.singleton_subset_iff.mpr hT)
  rw [tileUnion_singleton] at tileData
  obtain ⟨J, price, portionData⟩ := actual_portion_boxes hs h hi t
  have properAll (C : Cell) (hC : C ∈ F ∪ J) : proper C :=
    (Finset.mem_union.mp hC).elim (properF C) (portionData.1 C)
  have grid : sides (stripGroupPrefix U T (portion A i t)) ≤ 128 * (F ∪ J).card^2 := by
    apply group_grid_bound (F ∪ J) properAll
    intro p r u r' u' agree
    exact tilePrefix_agree wholeData.region tileData.region portionData.region
      (wholeData.agree (fun C hC => agree C (Finset.mem_union_left _ (subG hC))))
      (tileData.agree (fun C hC => agree C (Finset.mem_union_left _ (subH hC))))
      (portionData.agree (fun C hC => agree C (Finset.mem_union_right _ hC)))
  refine ⟨tilePrefix_region wholeData.region tileData.region portionData.region, grid.trans ?_⟩
  have allCount : (F ∪ J).card ≤ 2 * ((V.card + s+1) * (base s)^m) := by
    calc
      _ ≤ F.card + J.card := Finset.card_union_le _ _
      _ ≤ V.card * (2*(base s)^m) + 2*((s+1)*(base s)^m) := Nat.add_le_add count price
      _ = _ := by ring
  calc
    _ ≤ 128*(2 * ((V.card + s+1) * (base s)^m))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left allCount _)
    _ = _ := by ring

/-- Both prefixes of a group, including when the active tiles differ, use the
same original tile boxes. Only the active portions contribute further
supporting lines to the slab between them. -/
theorem strip_group_slab_sides (hs : 0 < s) (h : presents r X)
    {V U W : Finset Region} (subU : U ⊆ V) (subW : W ⊆ V)
    (actual : ∀ T ∈ V, ∃ i ∈ members X v, ∃ x ∈ interior (zone A i),
      component (zone A i) x = T)
    {i j : Index s} (hi : i ∈ members X v) (hj : j ∈ members X v)
    {T₀ T₁ : Region} (ht₀ : T₀ ∈ V) (ht₁ : T₁ ∈ V) (t u : ℝ) :
    let L := stripGroupPrefix U T₀ (portion A i t)
    let R := stripGroupPrefix W T₁ (portion A j u)
    IsRegion (closure (R \ L)) ∧
      sides (closure (R \ L)) ≤ 512 * ((V.card + 2*(s+1)) * (base s)^m)^2 := by
  let L := stripGroupPrefix U T₀ (portion A i t)
  let R := stripGroupPrefix W T₁ (portion A j u)
  obtain ⟨F, count, properF, supports⟩ :=
    group_boxes (fun T hT => actual_tile_boxes hs h (actual T hT))
  obtain ⟨F₀, subF₀, whole₀⟩ := supports U subU
  obtain ⟨F₁, subF₁, whole₁⟩ := supports W subW
  obtain ⟨G₀, subG₀, tile₀⟩ := supports {T₀} (Finset.singleton_subset_iff.mpr ht₀)
  obtain ⟨G₁, subG₁, tile₁⟩ := supports {T₁} (Finset.singleton_subset_iff.mpr ht₁)
  rw [tileUnion_singleton] at tile₀ tile₁
  obtain ⟨J₀, price₀, portion₀⟩ := actual_portion_boxes hs h hi t
  obtain ⟨J₁, price₁, portion₁⟩ := actual_portion_boxes hs h hj u
  have regL : IsRegion L := tilePrefix_region whole₀.region tile₀.region portion₀.region
  have regR : IsRegion R := tilePrefix_region whole₁.region tile₁.region portion₁.region
  let Z := F ∪ (J₀ ∪ J₁)
  have inF : F ⊆ Z := Finset.subset_union_left
  have inJ₀ : J₀ ⊆ Z := Finset.subset_union_left.trans Finset.subset_union_right
  have inJ₁ : J₁ ⊆ Z := Finset.subset_union_right.trans Finset.subset_union_right
  have properZ (C : Cell) (hC : C ∈ Z) : proper C :=
    (Finset.mem_union.mp hC).elim (properF C) (fun h =>
      (Finset.mem_union.mp h).elim (portion₀.1 C) (portion₁.1 C))
  have grid : sides (closure (R \ L)) ≤ 128 * Z.card^2 := by
    apply group_grid_bound Z properZ
    intro p a b a' b' agree
    have left : quadrant L p a b ↔ quadrant L p a' b' :=
      tilePrefix_agree whole₀.region tile₀.region portion₀.region
        (whole₀.agree (fun C hC => agree C (inF (subF₀ hC))))
        (tile₀.agree (fun C hC => agree C (inF (subG₀ hC))))
        (portion₀.agree (fun C hC => agree C (inJ₀ hC)))
    have right : quadrant R p a b ↔ quadrant R p a' b' :=
      tilePrefix_agree whole₁.region tile₁.region portion₁.region
        (whole₁.agree (fun C hC => agree C (inF (subF₁ hC))))
        (tile₁.agree (fun C hC => agree C (inF (subG₁ hC))))
        (portion₁.agree (fun C hC => agree C (inJ₁ hC)))
    rw [quadrant_slab_iff regR regL, quadrant_slab_iff regR regL]
    exact and_congr right (not_congr left)
  refine ⟨regular_difference regL regR, grid.trans ?_⟩
  have allCount : Z.card ≤ 2 * ((V.card + 2*(s+1)) * (base s)^m) := by
    calc
      _ ≤ F.card + (J₀ ∪ J₁).card := Finset.card_union_le _ _
      _ ≤ F.card + (J₀.card + J₁.card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ V.card * (2*(base s)^m) + (2*((s+1)*(base s)^m) + 2*((s+1)*(base s)^m)) :=
        Nat.add_le_add count (Nat.add_le_add price₀ price₁)
      _ = _ := by ring
  calc
    _ ≤ 128*(2 * ((V.card + 2*(s+1)) * (base s)^m))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left allCount _)
    _ = _ := by ring

/-- Two prefixes in the same tile are ordered by their strip portions. -/
theorem strip_group_prefix_mono {U : Finset Region} {T P Q : Region} (sub : P ⊆ Q) :
    stripGroupPrefix U T P ⊆ stripGroupPrefix U T Q :=
  Set.union_subset_union Set.Subset.rfl
    (closure_mono (Set.inter_subset_inter Set.Subset.rfl (interior_mono sub)))

/-- Advancing to a new tile makes the earlier active tile a finished tile. -/
theorem strip_group_prefix_next {U W : Finset Region} {T T' P Q : Region}
    (sub : U ⊆ W) (finished : T ∈ W) (closed : IsClosed T) :
    stripGroupPrefix U T P ⊆ stripGroupPrefix W T' Q := by
  rintro p (old | active)
  · obtain ⟨Z, hZ, hit⟩ := Set.mem_iUnion₂.mp old
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨Z, sub hZ, hit⟩)
  · exact Or.inl (Set.mem_iUnion₂.mpr ⟨T, finished, closure_minimal
      (Set.inter_subset_left.trans interior_subset) closed active⟩)

/-- A nested pair yields a closed slab covering the increment and with
interior disjoint from the earlier prefix's interior. -/
theorem group_slab_partition {P Q : Region} (sub : P ⊆ Q) (closed : IsClosed Q) :
    P ∪ closure (Q \ P) = Q ∧ Disjoint (interior P) (interior (closure (Q \ P))) := by
  refine ⟨Set.Subset.antisymm (Set.union_subset sub (closure_minimal Set.sdiff_subset closed)) ?_,
    ?_⟩
  · intro p hp
    by_cases hP : p ∈ P
    · exact Or.inl hP
    · exact Or.inr (subset_closure ⟨hp, hP⟩)
  · have apart : Disjoint (Q \ P) (interior P) :=
      Set.disjoint_sdiff_left.mono_right interior_subset
    exact (apart.closure_left isOpen_interior).symm.mono_right interior_subset

/-- Concatenating the individual strip sweeps in any tile order yields nested
group prefixes. The order between two readings of the same tile is the local
strip-prefix order, which also applies to cyclic strips. -/
theorem strip_group_linear_prefixes (hs : 0 < s) (h : presents r X)
    (order : List Region) (index : Fin order.length → Index s)
    (origin : ∀ k, index k ∈ members X v ∧
      ∃ x ∈ interior (zone A (index k)), component (zone A (index k)) x = order[k.val])
    (k j : Fin order.length) (t u : ℝ) :
    let P := stripGroupPrefix (order.take k.val).toFinset order[k.val] (portion A (index k) t)
    let Q := stripGroupPrefix (order.take j.val).toFinset order[j.val] (portion A (index j) u)
    P ⊆ Q ∨ Q ⊆ P := by
  classical
  have earlier (a b : Fin order.length) (hab : a.val < b.val) (α β : ℝ) :
      stripGroupPrefix (order.take a.val).toFinset order[a.val] (portion A (index a) α) ⊆
      stripGroupPrefix (order.take b.val).toFinset order[b.val] (portion A (index b) β) := by
    apply strip_group_prefix_next
    · intro T ht
      obtain ⟨i, hi, eq⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp ht)
      exact List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr
        ⟨i, hi.trans_le (min_le_min hab.le le_rfl), eq⟩)
    · exact List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr
        ⟨a.val, lt_min hab a.isLt, rfl⟩)
    · obtain ⟨x, _, eq⟩ := (origin a).2
      rw [← eq]
      exact isClosed_closure
  rcases lt_trichotomy k.val j.val with lt | eq | gt
  · exact Or.inl (earlier k j lt t u)
  · have same : k = j := Fin.ext eq
    subst j
    have ordered := (whole_geometry hs h (origin k).1).2.2.1 t u
    exact ordered.imp strip_group_prefix_mono strip_group_prefix_mono
  · exact Or.inr (earlier j k gt u t)

end Lax610153Proofs
