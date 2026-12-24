import Lax610153Proofs.GapCells
import Lax610153Proofs.SweptBands

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.Spines
open Lax610153.Groups Lax610153.Panels Lax610153.Predecessor Lax610153.TimeRanges
open Lax610153.StripPrefixes Lax610153.BandRegions Lax610153.Bands
open Lax610153.Versions (Record)
open scoped Classical

private theorem grid_gap (X : Finset ℝ) {a b x : ℝ} (ab : a < b)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ Set.Icc a b) :
    ∃ l r, l ∈ X ∧ r ∈ X ∧ a ≤ l ∧ l < r ∧ r ≤ b ∧
      x ∈ Set.Icc l r ∧ Disjoint (Set.Ioo l r) (X : Set ℝ) := by
  let E := (X : Set ℝ) ∩ Set.Ioo a b
  have fin : E.Finite := X.finite_toSet.subset Set.inter_subset_left
  obtain ⟨W, _, _, bounds, _, covers, _⟩ :=
    gap_cells ab fin (show E ⊆ Set.Ioo a b from Set.inter_subset_right)
  obtain ⟨p, hp, member⟩ := covers x hx
  obtain ⟨left, strict, right, endL, endR, disj⟩ := bounds p hp
  have endMem {c t : ℝ} (hc : c ∈ X) (ht : t ∈ insert c E) : t ∈ X := by
    rcases Set.mem_insert_iff.mp ht with rfl | h
    · exact hc
    · exact h.1
  refine ⟨p.1, p.2, endMem ha endL, endMem hb endR, left, strict, right, member, ?_⟩
  exact Set.disjoint_left.mpr fun t ht hX =>
    Set.disjoint_left.mp disj ht ⟨hX, left.trans_lt ht.1, ht.2.trans_le right⟩

private theorem gap_inside {l r a b t : ℝ} (ht : t ∈ Set.Ioo l r)
    (hQ : t ∈ Set.Icc a b) (ha : a ∉ Set.Ioo l r) (hb : b ∉ Set.Ioo l r) :
    a ≤ l ∧ r ≤ b := by
  constructor
  · by_contra! lt
    exact ha ⟨lt, hQ.1.trans_lt ht.2⟩
  · by_contra! lt
    exact hb ⟨ht.1.trans_le hQ.2, lt⟩

private theorem closed_area {H : Set Cell} (fin : H.Finite) : IsClosed (area H) :=
  fin.isClosed_biUnion fun _ _ => isClosed_Icc.prod isClosed_Icc

private theorem closed_of_open_box {R : Cell} (hR : proper R) :
    closure (openBox R) = boxSet R := by
  rw [openBox, boxSet, closure_prod_eq, closure_Ioo hR.1.ne, closure_Ioo hR.2.ne]

private theorem open_box_subset_closed (R : Cell) : openBox R ⊆ boxSet R :=
  fun _ hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩

private theorem grid_cells_finite (H : Set Cell) (X Y : Finset ℝ)
    (hx : ∀ R ∈ H, R.x.lo ∈ X ∧ R.x.hi ∈ X)
    (hy : ∀ R ∈ H, R.y.lo ∈ Y ∧ R.y.hi ∈ Y) : H.Finite := by
  let key (R : Cell) := ((R.x.lo, R.x.hi), (R.y.lo, R.y.hi))
  let G := ((X : Set ℝ) ×ˢ (X : Set ℝ)) ×ˢ ((Y : Set ℝ) ×ˢ (Y : Set ℝ))
  have finite : G.Finite :=
    (X.finite_toSet.prod X.finite_toSet).prod (Y.finite_toSet.prod Y.finite_toSet)
  have injective : Function.Injective key := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨e, f⟩, ⟨g, h⟩⟩ eq
    change ((a, b), (c, d)) = ((e, f), (g, h)) at eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := eq
    rfl
  have maps : Set.MapsTo key H G := fun R hR => ⟨hx R hR, hy R hR⟩
  exact Set.Finite.of_injOn maps injective.injOn finite

private theorem family_grid_bound (H : Set Cell) (fin : H.Finite) (X Y : Finset ℝ)
    (hx : ∀ R ∈ H, R.x.lo ∈ X ∧ R.x.hi ∈ X)
    (hy : ∀ R ∈ H, R.y.lo ∈ Y ∧ R.y.hi ∈ Y) :
    sides (area H) ≤ X.card * Y.card * 2 := by
  let := fin.fintype
  let k := Fintype.card ↥H
  let e : Fin k ≃ ↥H := (Fintype.equivFin ↥H).symm
  let R (i : Fin k) : Cell := (e i).1
  have eq : area H = ⋃ i, boxSet (R i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨Q, hQ, mem⟩ := Set.mem_iUnion₂.mp hz
      exact Set.mem_iUnion.mpr ⟨e.symm ⟨Q, hQ⟩, by
        simpa only [R, Equiv.apply_symm_apply] using mem⟩
    · intro hz
      obtain ⟨i, mem⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion₂.mpr ⟨R i, (e i).2, mem⟩
  rw [eq]
  exact grid_bound R X Y (fun i => hx _ (e i).2) (fun i => hy _ (e i).2)

private theorem rectangle_difference_grid (F G : Set Cell) (X Y : Finset ℝ)
    (properG : ∀ Q ∈ G, proper Q)
    (hx : ∀ Q ∈ F ∪ G, Q.x.lo ∈ X ∧ Q.x.hi ∈ X)
    (hy : ∀ Q ∈ F ∪ G, Q.y.lo ∈ Y ∧ Q.y.hi ∈ Y) :
    IsRegion (closure (area G \ area F)) ∧
      sides (closure (area G \ area F)) ≤ X.card * Y.card * 2 := by
  let H : Set Cell := {R | proper R ∧ (R.x.lo ∈ X ∧ R.x.hi ∈ X) ∧
    (R.y.lo ∈ Y ∧ R.y.hi ∈ Y) ∧ boxSet R ⊆ area G ∧ Disjoint (openBox R) (area F)}
  have hX : ∀ R ∈ H, R.x.lo ∈ X ∧ R.x.hi ∈ X := fun _ h => h.2.1
  have hY : ∀ R ∈ H, R.y.lo ∈ Y ∧ R.y.hi ∈ Y := fun _ h => h.2.2.1
  have fin := grid_cells_finite H X Y hX hY
  have eq : closure (area G \ area F) = area H := by
    apply Set.Subset.antisymm
    · apply closure_minimal _ (closed_area fin)
      rintro p ⟨inside, outside⟩
      obtain ⟨S, hS, here⟩ := Set.mem_iUnion₂.mp inside
      have xS := hx S (Or.inr hS)
      have yS := hy S (Or.inr hS)
      obtain ⟨l, r, xl, xr, lowX, width, highX, px, disjX⟩ :=
        grid_gap X (properG S hS).1 xS.1 xS.2 here.1
      obtain ⟨b, t, yb, yt, lowY, height, highY, py, disjY⟩ :=
        grid_gap Y (properG S hS).2 yS.1 yS.2 here.2
      let R : Cell := ⟨⟨l, r⟩, ⟨b, t⟩⟩
      refine Set.mem_iUnion₂.mpr ⟨R, ⟨⟨width, height⟩, ⟨xl, xr⟩, ⟨yb, yt⟩, ?_, ?_⟩, px, py⟩
      · intro q hq
        exact Set.mem_iUnion₂.mpr ⟨S, hS,
          ⟨lowX.trans hq.1.1, hq.1.2.trans highX⟩, ⟨lowY.trans hq.2.1, hq.2.2.trans highY⟩⟩
      · apply Set.disjoint_left.mpr
        intro q hq old
        obtain ⟨Q, hQ, inQ⟩ := Set.mem_iUnion₂.mp old
        have xQ := hx Q (Or.inl hQ)
        have yQ := hy Q (Or.inl hQ)
        obtain ⟨a, c⟩ := gap_inside hq.1 inQ.1
          (fun h => Set.disjoint_left.mp disjX h xQ.1)
          (fun h => Set.disjoint_left.mp disjX h xQ.2)
        obtain ⟨d, e⟩ := gap_inside hq.2 inQ.2
          (fun h => Set.disjoint_left.mp disjY h yQ.1)
          (fun h => Set.disjoint_left.mp disjY h yQ.2)
        exact outside (Set.mem_iUnion₂.mpr ⟨Q, hQ,
          ⟨a.trans px.1, px.2.trans c⟩, ⟨d.trans py.1, py.2.trans e⟩⟩)
    · intro p hp
      obtain ⟨R, hR, inside⟩ := Set.mem_iUnion₂.mp hp
      have sub : openBox R ⊆ area G \ area F := fun z hz =>
        ⟨hR.2.2.2.1 (open_box_subset_closed R hz), Set.disjoint_left.mp hR.2.2.2.2 hz⟩
      rw [← closed_of_open_box hR.1] at inside
      exact closure_mono sub inside
  rw [eq]
  exact ⟨(family_grid H fin fun _ hR => hR.1).1, family_grid_bound H fin X Y hX hY⟩

/-- The closure of a difference of rectangle unions is itself a region. Its
boundary corners lie on the grid of the input sides. -/
theorem rectangle_difference_complexity (F G : Set Cell) (ff : F.Finite) (fg : G.Finite)
    (pg : ∀ Q ∈ G, proper Q) :
    IsRegion (closure (area G \ area F)) ∧
      sides (closure (area G \ area F)) ≤ 8 * (F.ncard + G.ncard)^2 := by
  let fin := ff.union fg
  let E := fin.toFinset
  let coords (I : Cell → Interval ℝ) : Finset ℝ :=
    (E.image fun i => (I i).lo) ∪ (E.image fun i => (I i).hi)
  have size : E.card ≤ F.ncard + G.ncard :=
    (Set.ncard_eq_toFinset_card _ fin).symm.le.trans (Set.ncard_union_le F G)
  have bound (I : Cell → Interval ℝ) : (coords I).card ≤ 2 * (F.ncard + G.ncard) :=
    (Finset.card_union_le _ _).trans ((Nat.add_le_add
      (Finset.card_image_le.trans size) (Finset.card_image_le.trans size)).trans (by omega))
  have edges (I : Cell → Interval ℝ) (i : Cell) (hi : i ∈ F ∪ G) :
      (I i).lo ∈ coords I ∧ (I i).hi ∈ coords I :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (fin.mem_toFinset.mpr hi)),
     Finset.mem_union_right _ (Finset.mem_image_of_mem _ (fin.mem_toFinset.mpr hi))⟩
  obtain ⟨reg, price⟩ := rectangle_difference_grid F G (coords Box.x) (coords Box.y) pg
    (edges Box.x) (edges Box.y)
  refine ⟨reg, price.trans ?_⟩
  calc
    _ ≤ (2 * (F.ncard + G.ncard)) * (2 * (F.ncard + G.ncard)) * 2 :=
      Nat.mul_le_mul_right 2 (Nat.mul_le_mul (bound _) (bound _))
    _ = 8 * (F.ncard + G.ncard)^2 := by ring

variable {B : Cell} {A : Source B} {m s n : ℕ} {f g : Tick → Prop}

/-- Each interval of a formal prefix contributes at most two proper boxes. -/
theorem sweep_boxes (r : Record A m s) (sf : ∀ x, f x → x ∈ states r) (rf : intervals f n) :
    ∃ F : Set Cell, F.Finite ∧ F.ncard ≤ 2*n ∧ (∀ Q ∈ F, proper Q) ∧ sweep A f = area F := by
  obtain ⟨W, fin, size, bands, exactly⟩ := rf
  obtain ⟨valid, eq⟩ := sweep_eq r sf fin bands exactly
  obtain ⟨F, finF, count, propr, boxes⟩ :=
    slice_boxes W fin (fun I => (A.m (panel I)).part (lower I) (upper I))
      (fun I hI => (part_valid (A.valid _ (valid I hI).1) (valid I hI).2).1)
  exact ⟨F, finF, count.trans (Nat.mul_le_mul_left _ size), propr, eq.trans boxes.symm⟩

/-- Slabs from two sweep prefixes use only the grid of the two box families
(§2.3, lines 784–785). The closure supplies the slab's boundary. -/
theorem slab_complexity (r : Record A m s)
    (sf : ∀ x, f x → x ∈ states r) (sg : ∀ x, g x → x ∈ states r)
    (rf : intervals f n) (rg : intervals g n) :
    IsRegion (closure (sweep A g \ sweep A f)) ∧
      sides (closure (sweep A g \ sweep A f)) ≤ 128*n^2 := by
  obtain ⟨F, ff, nf, _, eqf⟩ := sweep_boxes r sf rf
  obtain ⟨G, fg, ng, pg, eqg⟩ := sweep_boxes r sg rg
  rw [eqf, eqg]
  obtain ⟨reg, count⟩ := rectangle_difference_complexity F G ff fg pg
  have sum : F.ncard + G.ncard ≤ 4*n := by omega
  refine ⟨reg, count.trans ?_⟩
  calc
    _ ≤ 8 * (4*n)^2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left sum 2)
    _ = 128*n^2 := by ring

end Lax610153Proofs
