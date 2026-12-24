import Lax610153Proofs.GroupState
import Lax610153Proofs.JointMotion
import Lax610153Proofs.CorrectionCost

/-!
# Motion and initialization of the grouped overlay
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.SegmentTrees
open scoped Classical

private theorem moved_interior_iff (f g : ℝ ≃o ℝ) {P : Region} {p : Point} :
    axisMap f g p ∈ interior (axisMap f g '' P) ↔ p ∈ interior P := by
  rw [← axis_image_interior]
  constructor
  · rintro ⟨q, hq, eq⟩
    exact (axisMap f g).injective eq ▸ hq
  · exact fun h => ⟨p, h, rfl⟩

private theorem moved_reflex_iff (f g : ℝ ≃o ℝ) {P : Region} {p : Point} :
    reflexAt (axisMap f g '' P) (axisMap f g p) ↔ reflexAt P p := by
  simp only [reflexAt, axis_quadrant_iff]

private theorem moved_reflex_count (f g : ℝ ≃o ℝ) (P : Region) :
    {p | reflexAt (axisMap f g '' P) p}.ncard = {p | reflexAt P p}.ncard := by
  have image : {p | reflexAt (axisMap f g '' P) p} = axisMap f g '' {p | reflexAt P p} := by
    ext p
    constructor
    · intro h
      let q := (axisMap f g).symm p
      have eq : axisMap f g q = p := (axisMap f g).apply_symm_apply p
      exact ⟨q, (moved_reflex_iff f g).mp (eq.symm ▸ h), eq⟩
    · rintro ⟨q, hq, rfl⟩
      exact (moved_reflex_iff f g).mpr hq
  rw [image, Set.ncard_image_of_injective _ (axisMap f g).injective]

private theorem moved_mark_count (f g : ℝ ≃o ℝ) (P : Region) (M : Finset Point) :
    ((M.image (axisMap f g)).filter (· ∈ interior (axisMap f g '' P))).card =
      (M.filter (· ∈ interior P)).card := by
  classical
  have eq : (M.image (axisMap f g)).filter (· ∈ interior (axisMap f g '' P)) =
      (M.filter (· ∈ interior P)).image (axisMap f g) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hp⟩
      exact ⟨q, ⟨hq, (moved_interior_iff f g).mp hp⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hin⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, (moved_interior_iff f g).mpr hin⟩
  rw [eq, Finset.card_image_of_injective _ (axisMap f g).injective]

/-- Move the active leaves, recorded corners and marks by the same frame-fixing
axis homeomorphism. Segments stay in their moved leaves, and every mark
inside a current group stays inside that group. -/
theorem group_shift {ι : Type} {B : Box ℝ} {S : ι → Segment} {V : Finset ι}
    {G a : ℕ} {F : Finset Region} (size : proper B)
    (cur : CurrentGroups B S V G F a) {Z : Set ℝ} (fin : Z.Countable) :
    ∃ H old M, GroupState B S V G F a H old M ∧
      ∀ p ∈ old, p.1 ∉ Z ∧ p.2 ∉ Z := by
  classical
  obtain ⟨H, old, M, st⟩ := cur
  let requireInside := (V ×ˢ st.finite.toFinset).filter fun x => points (S x.1) ⊆ interior x.2
  let keepMarks := (F ×ˢ M).filter fun x => x.2 ∈ interior x.1
  have compact (x : ι × Region) (_ : x ∈ requireInside) : IsCompact (points (S x.1)) := by
    unfold points
    split
    · exact isCompact_singleton.prod isCompact_Icc
    · exact isCompact_Icc.prod isCompact_singleton
  have inside (x : ι × Region) (hx : x ∈ requireInside) : points (S x.1) ⊆ interior x.2 :=
    (Finset.mem_filter.mp hx).2
  have marked (x : Region × Point) (hx : x ∈ keepMarks) : x.2 ∈ interior x.1 :=
    (Finset.mem_filter.mp hx).2
  obtain ⟨f, g, _, _, frame, avoids, contains, stays⟩ :=
    joint_motion size old st.within fin requireInside (points ∘ S ∘ Prod.fst) Prod.snd
      compact inside keepMarks Prod.snd (interior ∘ Prod.fst) (fun _ _ => isOpen_interior) marked
  let move := axisMap f g
  let moveRegion (P : Region) : Region := move '' P
  have moveFrame : move '' interior (boxSet B) = interior (boxSet B) := by
    rw [axis_image_interior, frame]
  refine ⟨moveRegion '' H, old.image move, M.image move,
    ⟨?_, st.finite.image _, ?_, ?_, Finset.card_image_le.trans st.small, ?_, ?_⟩, ?_⟩
  · have transformed := axis_tree f g st.tree
    rw [frame] at transformed
    exact transformed
  · intro i hi
    obtain ⟨P, hP, inP⟩ := st.located i hi
    refine ⟨moveRegion P, Set.mem_image_of_mem _ hP, ?_⟩
    exact contains (i, P) (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hi, st.finite.mem_toFinset.mpr hP⟩, inP⟩)
  · intro Q hQ
    obtain ⟨x, hx, inQ⟩ := st.mark Q hQ
    exact ⟨move x, Finset.mem_image_of_mem _ hx,
      stays (Q, x) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hQ, hx⟩, inQ⟩)⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact moveFrame ▸ Set.mem_image_of_mem move (st.within x hx)
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨reg, sidesP, reflexP, markP, earlier⟩ := st.leaves P hP
    change IsRegion (axisMap f g '' P) ∧ sides (axisMap f g '' P) ≤ 512*G^2 ∧
      {p | reflexAt (axisMap f g '' P) p}.ncard ≤ 2*G ∧
      ((M.image (axisMap f g)).filter (· ∈ interior (axisMap f g '' P))).card ≤ G ∧ _
    rw [axis_sides, moved_reflex_count, moved_mark_count]
    refine ⟨(axis_region_iff f g P).mpr reg, sidesP, reflexP, markP, ?_⟩
    intro p hp href
    have pre : p ∈ move '' interior (boxSet B) := moveFrame.symm ▸ hp
    obtain ⟨q, hq, rfl⟩ := pre
    exact Finset.mem_image_of_mem _ (earlier q hq ((moved_reflex_iff f g).mp href))
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact avoids x hx

/-- The one-region overlay has one interior mark and no earlier reflex corner. -/
theorem group_start {ι : Type} {B : Box ℝ} {S : ι → Segment} {V : Finset ι} {G : ℕ}
    (size : proper B) (input : Free S V B) (hg : 8 ≤ G) :
    CurrentGroups B S V G {boxSet B} 0 := by
  classical
  have reg : IsRegion (boxSet B) := by
    refine ⟨1, fun _ => B, fun _ => size, ?_⟩
    rw [Set.iUnion_const]
  obtain ⟨x, hx⟩ := box_open_nonempty size
  have noReflex (p : Point) (h : reflexAt (boxSet B) p) : False := by
    have inBox := reflex_inside_frame Set.Subset.rfl h
    obtain ⟨r, u, missing, _⟩ := h
    exact missing ((interior_quadrants (region_isClosed reg)).mp inBox r u)
  have reflexCount : {p | reflexAt (boxSet B) p}.ncard = 0 := by
    have empty : {p | reflexAt (boxSet B) p} = ∅ := Set.eq_empty_iff_forall_notMem.mpr noReflex
    rw [empty, Set.ncard_empty]
  have gpos : 0 < G := by omega
  have treeCap : sides (boxSet B) ≤ 10^100 * G^8 :=
    (box_sides_le_eight B).trans
      ((by norm_num : 8 ≤ 10^100).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos gpos)))
  have leafCap : sides (boxSet B) ≤ 512 * G^2 :=
    (box_sides_le_eight B).trans
      ((by norm_num : 8 ≤ 512).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos gpos)))
  refine ⟨{boxSet B}, ∅, {x}, ⟨.leaf _ reg treeCap, Set.finite_singleton _, ?_,
    ?_, by simp, by simp, ?_⟩⟩
  · intro i hi
    exact ⟨boxSet B, Set.mem_singleton _, by
      simpa only [boxSet, openBox, interior_prod_eq, interior_Icc] using input.inside i hi⟩
  · intro Q hQ
    obtain rfl := Finset.mem_singleton.mp hQ
    exact ⟨x, Finset.mem_singleton_self _, hx⟩
  · intro P hP
    obtain rfl := Set.mem_singleton_iff.mp hP
    refine ⟨reg, leafCap, by rw [reflexCount]; exact Nat.zero_le _,
      (Finset.card_filter_le _ _).trans (by simpa using (show 1 ≤ G by omega)), ?_⟩
    exact fun p _ href => (noReflex p href).elim

end Lax610153Proofs
