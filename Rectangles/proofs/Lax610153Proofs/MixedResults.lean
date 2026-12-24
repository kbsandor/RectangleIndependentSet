import Lax610153Proofs.TileMixed
import Lax610153Proofs.Excess

/-!
# What remains to be counted

The tiling and its labels exist. The last theorem displays the two
remaining incidence equalities of lines 316–319 as hypotheses.
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}

theorem labelled_tiling (size : proper B) (h : Diagram B D) (done : Complete B D E) :
    ∃ (F : Finset (Box ℝ)) (L : Box ℝ → Labels),
      (∀ R, R ∈ F ↔ Tile B (walls B D E) R) ∧
      ∀ R (t : Tile B (walls B D E) R), labelled B D E R t.size (L R) := by
  classical
  have fin := (extended_tiling size h done).finite
  let L (R : Box ℝ) := if t : Tile B (walls B D E) R
    then (tile_labels h done.1 t).choose else (⟨none,none,none,none⟩ : Labels)
  refine ⟨fin.toFinset,L,fun R => fin.mem_toFinset,?_⟩
  intro R t
  unfold L
  rw [dif_pos t]
  exact (tile_labels h done.1 t).choose_spec.1

theorem contact_count (h : Diagram B D) (m : SpinesOf D M) (done : Complete B D E) :
    E.ncard = 2 * M.ncard + 2 * (D \ M).ncard := by
  have := Set.ncard_sdiff_add_ncard_of_subset m.sub h.finite
  rw [tip_count h done]
  omega

theorem count_from_sectors (h : Diagram B D) (m : SpinesOf D M) (ne : M.Nonempty)
    (done : Complete B D E) (F : Finset (Box ℝ)) (L : Box ℝ → Labels)
    (all : ∀ R, R ∈ F ↔ Tile B (walls B D E) R)
    (lab : ∀ R (t : Tile B (walls B D E) R), labelled B D E R t.size (L R))
    (sectors : 4 * F.card = 4 + 2 * E.ncard + 4 * (D \ M).ncard)
    (incidences : ∑ R ∈ F, mixed (L R) = 2 * E.ncard) :
    F.card + M.ncard = E.ncard + 1 ∧
    (∑ R ∈ F, (mixed (L R) - 2)) + 2 = 2 * M.ncard ∧
    (F.filter (fun R => 2 < mixed (L R))).card + 2 ≤ 2 * M.ncard := by
  have count := tiling_count sectors (contact_count h m done)
  refine ⟨count,mixed_excess F (fun R => mixed (L R)) count incidences ?_⟩
  intro R hr
  have t := (all R).mp hr
  exact tile_mixed_lower h m (ne.mono m.sub) t (lab R t)

end Lax610153Proofs
