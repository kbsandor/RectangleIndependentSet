import Lax610153.StripPolicy
import Lax610153Proofs.BandOverlay
import Lax610153Proofs.BothWindows

namespace Lax610153Proofs
open Lax610153.Bands Lax610153.TimeRanges Lax610153.Walks Lax610153.StripPolicy

variable {D : Set Tick} {F G : Set (Set Tick)} {P Q : Lax610153.Walks.System}

theorem chart_join (h : Charts D P F) (g : Split D G) :
    Charts D P (overlap F G) ∧ (overlap F G).ncard ≤ F.ncard + G.ncard ∧
      ∀ I ∈ overlap F G, ∃ J ∈ G, I ⊆ J := by
  obtain ⟨pieces, count⟩ := band_overlay h.toSplit.toPieces g.toPieces
  have cover : ⋃₀ overlap F G = D := by
    ext x
    constructor
    · rintro ⟨K, ⟨_, I, hI, J, _, rfl⟩, hx⟩
      exact h.union ▸ Set.mem_sUnion_of_mem hx.1 hI
    · intro hx
      obtain ⟨I, hI, hxI⟩ := Set.mem_sUnion.mp (h.union.symm ▸ hx)
      obtain ⟨J, hJ, hxJ⟩ := Set.mem_sUnion.mp (g.union.symm ▸ hx)
      have member : x ∈ I ∩ J := ⟨hxI, hxJ⟩
      exact Set.mem_sUnion_of_mem member ⟨⟨x, member⟩, I, hI, J, hJ, rfl⟩
  refine ⟨⟨⟨pieces, cover⟩, ?_, ?_, ?_, h.stays, h.flip⟩, count, ?_⟩
  · rintro _ ⟨_, I, hI, _, _, rfl⟩ x hx y hy
    exact h.start I hI x hx.1 y hy.1
  · rintro _ ⟨_, I, hI, _, _, rfl⟩ x hx y hy
    exact h.status I hI x hx.1 y hy.1
  · rintro _ ⟨_, I, hI, _, _, rfl⟩ x hx y hy u v xu yv
    exact h.arrive I hI x hx.1 y hy.1 u v xu yv
  · rintro _ ⟨_, I, _, J, hJ, rfl⟩
    exact ⟨J, hJ, Set.inter_subset_right⟩

theorem color_chart {N : ℕ} {f : Tick → Fin (N + 1)}
    (h : Charts D P F) (col : Colors D Q N f) :
    ∃ G, Charts D P G ∧ G.ncard ≤ F.ncard + N ∧
      ∀ x y, constantOn G x y → f x = f y := by
  obtain ⟨C, c, size, mono, _⟩ := col
  obtain ⟨refined, cost, restrict⟩ := chart_join h c.toSplit
  refine ⟨overlap F C, refined, cost.trans (Nat.add_le_add_left size _), ?_⟩
  rintro x y ⟨I, hI, hx, hy⟩
  obtain ⟨J, hJ, included⟩ := restrict I hI
  exact mono J hJ x (included hx) y (included hy)

theorem chart_image_flip_mem {I : Set Tick} {x : Tick} :
    x ∈ other '' I ↔ other x ∈ I := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa only [other_other] using hz
  · exact fun hx => ⟨other x, hx, other_other x⟩

theorem chart_flipped_split (g : Split D G) (closedFlip : ∀ x ∈ D, other x ∈ D) :
    Split D ((fun I : Set Tick => other '' I) '' G) := by
  refine ⟨⟨g.finite.image _, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨I, hI, rfl⟩
    exact flip_band (g.band I hI)
  · rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩ ne
    have diff : I ≠ J := fun eq => ne (congrArg (fun K : Set Tick => other '' K) eq)
    exact Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (g.apart hI hJ diff)
        (chart_image_flip_mem.mp hx) (chart_image_flip_mem.mp hy)
  · ext x
    constructor
    · rintro ⟨_, ⟨I, hI, rfl⟩, hx⟩
      have otherIn : other x ∈ D := g.union ▸ Set.mem_sUnion_of_mem (chart_image_flip_mem.mp hx) hI
      simpa only [other_other] using closedFlip (other x) otherIn
    · intro hx
      obtain ⟨I, hI, otherIn⟩ := Set.mem_sUnion.mp (g.union.symm ▸ closedFlip x hx)
      exact Set.mem_sUnion_of_mem (chart_image_flip_mem.mpr otherIn) ⟨I, hI, rfl⟩

theorem paired_color_chart {N z : ℕ} {f : Tick → Fin (N + 1)}
    (h : Charts D P F) (col : ColorsWithin D Q N z f) :
    ∃ G, Charts D P G ∧ G.ncard ≤ F.ncard + 2 * z ∧
      ∀ x y, constantOn G x y → f x = f y ∧ f (other x) = f (other y) := by
  obtain ⟨C, c, size, mono, _⟩ := col
  obtain ⟨first, cost₁, restrict₁⟩ := chart_join h c.toSplit
  let flipped := (fun I : Set Tick => other '' I) '' C
  have flippedSplit : Split D flipped := chart_flipped_split c.toSplit h.flip
  obtain ⟨second, cost₂, restrict₂⟩ := chart_join first flippedSplit
  have flipCost : flipped.ncard ≤ C.ncard := Set.ncard_image_le c.finite
  refine ⟨overlap (overlap F C) flipped, second, by omega, ?_⟩
  rintro x y ⟨I, hI, hx, hy⟩
  obtain ⟨_, ⟨J', hJ', rfl⟩, incFlip⟩ := restrict₂ I hI
  obtain ⟨_, K, hK, _, _, eq⟩ := hI
  obtain ⟨J, hJ, incl⟩ := restrict₁ K hK
  exact ⟨mono J hJ x (incl ((eq ▸ hx).1)) y (incl ((eq ▸ hy).1)),
    mono J' hJ' _ (chart_image_flip_mem.mp (incFlip hx)) _ (chart_image_flip_mem.mp (incFlip hy))⟩

end Lax610153Proofs
