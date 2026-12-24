import Lax610153.Groups
import Lax610153Proofs.CornerInj
import Lax610153Proofs.MixedResults

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Lines Lax610153.Tiling Lax610153.Mixed
open Lax610153.Rotate Lax610153.Sectors Lax610153.Groups

private theorem range_card_le {α β : Type} [Finite α] (f : α → β) :
    (Set.range f).ncard ≤ Nat.card α := by
  simpa only [Set.image_univ, Set.ncard_univ] using
    (Set.ncard_image_le (f := f) (s := Set.univ) Set.finite_univ)

/-- The three reasons for setting aside a tile together account for at most eight
tiles per spine. -/
theorem exception_count {B : Cell} {D M : Set Rod} {E : Set Stroke}
    (h : Diagram B D) (m : SpinesOf D M) (done : Complete B D E)
    (F : Finset Cell) (L : Cell → Labels)
    (excess : (F.filter (fun R => 2 < mixed (L R))).card + 2 ≤ 2 * M.ncard)
    (frames : ∀ a : Dir, ∃! R, R ∈ F ∧ ∃ d, corner R d = corner B a)
    (stops : ∀ w ∈ E, ∃ f : Bool → Cell, ∀ R ∈ F, ∀ d,
      corner R d = stopAt w → ∃ a, f a = R) :
    ((F : Set Cell) \ good B M E L F).ncard ≤ 8 * M.ncard := by
  classical
  let many := F.filter (fun R => 2 < mixed (L R))
  let frameTile (a : Dir) : Cell := (frames a).exists.choose
  let S : Set Stroke := {w ∈ E | w.tip.rod ∈ M}
  have Sfinite : S.Finite := (drawn_info done.1).1.subset fun _ hw => hw.1
  let : Finite S := Sfinite
  let stopTile (u : S × Bool) : Cell := (stops u.1.1 u.1.2.1).choose u.2
  have cover : (F : Set Cell) \ good B M E L F ⊆
      ((many : Set Cell) ∪ Set.range frameTile) ∪ Set.range stopTile := by
    intro R hR
    have exceptional : Exceptional B M E L R := by
      by_contra ne
      exact hR.2 ⟨hR.1, ne⟩
    rcases exceptional with more | ⟨d, a, eq⟩ | ⟨d, w, hw, hm, eq⟩
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hR.1, more⟩))
    · have he := (frames a).unique (frames a).exists.choose_spec ⟨hR.1, d, eq⟩
      exact Or.inl (Or.inr ⟨a, he⟩)
    · obtain ⟨a, ha⟩ := (stops w hw).choose_spec R hR.1 d eq.symm
      exact Or.inr ⟨(⟨w, hw, hm⟩, a), ha⟩
  have frameCount : (Set.range frameTile).ncard ≤ 4 := by
    simpa only [Dir, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool] using
      range_card_le frameTile
  have spineCount : (Set.range stopTile).ncard ≤ 4 * M.ncard := by
    have bound := range_card_le stopTile
    rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Fintype.card_bool, show S.ncard = 2 * M.ncard from spine_stroke_count h m done] at bound
    omega
  have total := Set.ncard_le_ncard cover
    ((many.finite_toSet.union (Set.finite_range frameTile)).union (Set.finite_range stopTile))
  have sepStop := Set.ncard_union_le ((many : Set Cell) ∪ Set.range frameTile) (Set.range stopTile)
  have sepFrame := Set.ncard_union_le (many : Set Cell) (Set.range frameTile)
  rw [Set.ncard_coe_finset] at sepFrame
  change many.card + 2 ≤ 2 * M.ncard at excess
  omega

end Lax610153Proofs
