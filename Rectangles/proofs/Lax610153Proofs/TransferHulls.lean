import Lax610153Proofs.TransferResults

/-!
# Closed hulls of continuing bases, in physical spine coordinates

These hulls precede any change to the time coordinates on the two copies.
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}
variable {C : Set Cell} {x t : ℝ}

open Lax610153.Transfer
variable {D' M' : Set Rod} {E' : Set Stroke} {F' : Finset Cell}
variable {U V : Set (Set Cell)} {P P' : Set Cell → Set Rod}

/-- The local boundary test for an actual arm is equivalent to placing its
base strictly inside a designated port and its remaining points inside the panel. -/
theorem support_iff_port (c : Plan B D M E F L) (til : PanelTiling B D M E F U P)
    (hw : w ∈ E) (iw : w.tip.rod ∉ M) (bx : AtBase M w.tip.rod x) (hc : C ∈ U) :
    supported w.tip x (area C) ↔
      arm w.tip x ⊆ interior (area C) ∧ ∃ i ∈ P C, i.label = w.tip.rod.label ∧
        w.tip.rod.bar.level ∈ interior (port C i) ∧
        along w.tip.rod.bar x = along i.bar w.tip.rod.bar.level := by
  refine ⟨fun h => ⟨h.1,til.bases w hw iw x bx C hc h⟩, ?_⟩
  rintro ⟨inside,i,hi,lab,mid,eq⟩
  obtain ⟨im,⟨l,r,_,interval⟩,_,side⟩ := til.portData C hc i hi
  have dir := tooth_direction c.spines ⟨in_plan c hw,iw⟩ im lab.symm
  have flip : (!w.tip.rod.bar.vertical) = i.bar.vertical := by
    cases a : w.tip.rod.bar.vertical <;> cases b : i.bar.vertical <;> simp_all
  rw [interval, interior_Icc] at mid
  refine ⟨inside, fun a => ?_⟩
  rw [eq,flip]
  refine ⟨min (w.tip.rod.bar.level - l) (r - w.tip.rod.bar.level),
    lt_min (sub_pos.mpr mid.1) (sub_pos.mpr mid.2),?_⟩
  intro s hs
  have shiftEq : shift (along i.bar w.tip.rod.bar.level) i.bar.vertical a s =
      along i.bar (offset w.tip.rod.bar.level s a) := by
    cases hv : i.bar.vertical <;> simp [shift,along,hv]
  rw [shiftEq]
  apply (side _ ?_).1
  rw [interval]
  obtain ⟨hl,hr⟩ := le_min_iff.mp hs.2
  cases a <;> simp only [offset, Bool.false_eq_true, if_true, if_false, Set.mem_Icc] <;>
    constructor <;> linarith [hs.1, mid.1, mid.2]

private theorem entry_connected (til : PanelTiling B D M E F U P) {z : Entry}
    (hz : z ∈ entries U P) : (interior (port z.1 z.2)).OrdConnected := by
  obtain ⟨l,r,_,eq⟩ := (til.portData z.1 hz.1 z.2 hz.2).2.1
  rw [eq,interior_Icc]
  exact Set.ordConnected_Ioo

theorem common_apart (old : PanelTiling B D M E F U P)
    (newer : PanelTiling B D' M' E' F' V P') {z y : Entry × Entry}
    (hz : z ∈ overlaps U P V P') (hy : y ∈ overlaps U P V P')
    (eq : physical z.1 = physical y.1) (ne : z ≠ y) : Disjoint (common z) (common y) := by
  by_cases a : z.1 = y.1
  · have b : z.2 ≠ y.2 := fun b => ne (Prod.ext a b)
    exact (entries_apart newer _ _ hz.2.1 hy.2.1
      (hz.2.2.1.symm.trans (eq.trans hy.2.2.1)) b).mono Set.inter_subset_right Set.inter_subset_right
  exact (entries_apart old _ _ hz.1 hy.1 eq a).mono Set.inter_subset_left Set.inter_subset_left

/-- The intervals exist on the actual overlay. No extra interval is needed
for a singleton run, and an empty run uses the empty set. -/
theorem continuing_hulls (c : Plan B D M E F L) (old : PanelTiling B D M E F U P)
    (newer : PanelTiling B D' M' E' F' V P') :
    (overlaps U P V P').Finite ∧ (overlaps U P V P').ncard ≤ 2 * U.ncard + 2 * V.ncard ∧
    ∃ H : Entry × Entry → Set ℝ,
      (∀ z ∈ overlaps U P V P', Hull (sites M E z) (H z) ∧ H z ⊆ common z) ∧
      ∀ z ∈ overlaps U P V P', ∀ y ∈ overlaps U P V P',
        physical z.1 = physical y.1 → z ≠ y → Disjoint (H z) (H y) := by
  classical
  have fin := (entries_bound old).1.prod (entries_bound newer).1
  refine ⟨fin.subset (fun _ h => ⟨h.1,h.2.1⟩),overlay_count old newer,?_⟩
  have pick (z : Entry × Entry) (hz : z ∈ overlaps U P V P') :
      ∃ I, Hull (sites M E z) I ∧ I ⊆ common z := by
    have f : (sites M E z).Finite := by
      apply ((drawn_info c.done.1).1.image (fun v => v.tip.rod.bar.level)).subset
      rintro t ⟨_,v,hv,_,eq,_⟩
      exact ⟨v,hv,eq⟩
    rcases (sites M E z).eq_empty_or_nonempty with empty | any
    · exact ⟨∅,⟨empty.subset, Or.inl rfl⟩,Set.empty_subset _⟩
    obtain ⟨l,hl,low⟩ := Set.exists_min_image _ id f any
    obtain ⟨r,hr,high⟩ := Set.exists_max_image _ id f any
    refine ⟨Set.Icc l r, ⟨fun t ht => ⟨low t ht,high t ht⟩,
      Or.inr ⟨l,hl,r,hr,low _ hr,rfl⟩⟩,?_⟩
    exact ((entry_connected old hz.1).inter (entry_connected newer hz.2.1)).out hl.1 hr.1
  choose! H h using pick
  exact ⟨H,h,fun z hz y hy e n =>
    (common_apart old newer hz hy e n).mono (h z hz).2 (h y hy).2⟩

end Lax610153Proofs
