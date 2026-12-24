import Lax610153Proofs.GenericPanel
import Lax610153Proofs.SlabGrid

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Groups Lax610153.Panels Lax610153.Predecessor
open Lax610153.TimeRanges Lax610153.Bands Lax610153.BandRegions
open Lax610153.Versions (Record)
open Lax610153.StripPrefixes

/-- Any point of a proper closed box that belongs to the open region
lies in the same component as the box's whole interior. -/
private theorem box_component {Q : Cell} {U : Region} {x : Point}
    (properQ : proper Q) (sub : interior (boxSet Q) ⊆ U)
    (hx : x ∈ U) (inBox : x ∈ boxSet Q) :
    interior (boxSet Q) ⊆ connectedComponentIn U x := by
  have connected : IsPreconnected (interior (boxSet Q)) := by
    rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
    exact isPreconnected_Ioo.prod isPreconnected_Ioo
  have close : closure (interior (boxSet Q)) = boxSet Q := by
    rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq,
      closure_Ioo properQ.1.ne, closure_Ioo properQ.2.ne]
  have enlarged : IsPreconnected (insert x (interior (boxSet Q))) :=
    connected.subset_closure (Set.subset_insert _ _)
      (Set.insert_subset_iff.mpr ⟨close.symm ▸ inBox, subset_closure⟩)
  exact (Set.subset_insert _ _).trans (enlarged.subset_connectedComponentIn
    (Set.mem_insert _ _) (Set.insert_subset_iff.mpr ⟨hx, sub⟩))

private theorem box_has_interior {Q : Cell} (properQ : proper Q) :
    (interior (boxSet Q)).Nonempty := by
  rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
  exact (Set.nonempty_Ioo.mpr properQ.1).prod (Set.nonempty_Ioo.mpr properQ.2)

private theorem marks_for_boxes {F : Set Cell} (finite : F.Finite)
    (properBoxes : ∀ Q ∈ F, proper Q) {Z : Set ℝ} (count : Z.Countable) :
    ∃ M : Finset Point, M.card ≤ F.ncard ∧
      (∀ p ∈ M, p ∈ interior (area F) ∧ p.1 ∉ Z ∧ p.2 ∉ Z) ∧
      ∀ x ∈ interior (area F), ∃! p, p ∈ M ∧ p ∈ connectedComponentIn (interior (area F)) x := by
  classical
  let U := interior (area F)
  have sub (Q : Cell) (hQ : Q ∈ F) : interior (boxSet Q) ⊆ U :=
    interior_mono (fun _ hp => Set.mem_iUnion₂.mpr ⟨Q, hQ, hp⟩)
  choose! sample sampleIn sampleX sampleY using fun Q hQ =>
    generic_open_point isOpen_interior (box_has_interior (properBoxes Q hQ)) count
  let K := finite.toFinset.image sample
  have good (p : Point) (hp : p ∈ K) : p ∈ U ∧ p.1 ∉ Z ∧ p.2 ∉ Z := by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hp
    have inF := finite.mem_toFinset.mp hQ
    exact ⟨sub Q inF (sampleIn Q inF), sampleX Q inF, sampleY Q inF⟩
  have hits (x : Point) (hx : x ∈ U) : ∃ p ∈ K, p ∈ connectedComponentIn U x := by
    obtain ⟨Q, hQ, inBox⟩ := Set.mem_iUnion₂.mp (interior_subset hx)
    exact ⟨sample Q, Finset.mem_image_of_mem _ (finite.mem_toFinset.mpr hQ),
      box_component (properBoxes Q hQ) (sub Q hQ) hx inBox (sampleIn Q hQ)⟩
  let G := K.image (connectedComponentIn U)
  have hasSample (C : ↥(G : Set Region)) :
      ∃ p ∈ K, connectedComponentIn U p = (C : Region) :=
    Finset.mem_image.mp C.property
  choose rep repIn repComponent using hasSample
  let M := G.attach.image rep
  have size : M.card ≤ F.ncard := by
    calc
      _ ≤ G.attach.card := Finset.card_image_le
      _ = G.card := Finset.card_attach
      _ ≤ K.card := Finset.card_image_le
      _ ≤ finite.toFinset.card := Finset.card_image_le
      _ = F.ncard := (Set.ncard_eq_toFinset_card F finite).symm
  refine ⟨M, size, ?_, ?_⟩
  · intro p hp
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hp
    exact good _ (repIn C)
  · intro x hx
    obtain ⟨p, hp, near⟩ := hits x hx
    have inG : connectedComponentIn U x ∈ G := by
      rw [connectedComponentIn_eq near]
      exact Finset.mem_image_of_mem _ hp
    let C : ↥(G : Set Region) := ⟨connectedComponentIn U x, inG⟩
    have picked : rep C ∈ connectedComponentIn U x := by
      change rep C ∈ (C : Region)
      rw [← repComponent C]
      exact mem_connectedComponentIn (good _ (repIn C)).1
    refine ⟨rep C, ⟨Finset.mem_image_of_mem _ (Finset.mem_attach G C), picked⟩, ?_⟩
    rintro q ⟨hq, hcomp⟩
    obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hq
    have component : (D : Region) = (C : Region) :=
      (repComponent D).symm.trans (connectedComponentIn_eq hcomp).symm
    exact congrArg rep (Subtype.ext component)

/-- Choose exactly one generic mark in each component of a strip
interior. At most two proper boxes per time interval can contribute
components, including when the entire sweep is empty. -/
theorem component_marks {B : Cell} {A : Source B} {m s n : ℕ} {f : Tick → Prop}
    (r : Record A m s) (sf : ∀ x, f x → x ∈ states r) (rf : intervals f n)
    {Z : Set ℝ} (count : Z.Countable) :
    ∃ M : Finset Point, M.card ≤ 2 * n ∧
      (∀ p ∈ M, p ∈ interior (sweep A f) ∧ p.1 ∉ Z ∧ p.2 ∉ Z) ∧
      ∀ x ∈ interior (sweep A f),
        ∃! p, p ∈ M ∧ p ∈ connectedComponentIn (interior (sweep A f)) x := by
  obtain ⟨F, finite, size, properBoxes, eq⟩ := sweep_boxes r sf rf
  rw [eq]
  obtain ⟨M, card, generic, unique⟩ := marks_for_boxes finite properBoxes count
  exact ⟨M, card.trans size, generic, unique⟩

end Lax610153Proofs
