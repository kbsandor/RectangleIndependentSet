import Lax610153Proofs.CornerKeys

/-!
# Sector identities for the actual tiling, lines 314–320

Frame corners, stops and crossings have different carrier labels.
This separates the three families even before counting directions.
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}

private theorem frame_not_stop (c : Plan B D M E F L) (hw : w ∈ E) (d : Dir) :
    corner B d ≠ stopAt w := by
  intro eq
  obtain ⟨a,b⟩ := frame_carriers B D E d
  rw [eq] at a b
  exact stop_labels_differ c.diagram c.done.1 hw a b rfl

private theorem frame_not_base (c : Plan B D M E F L)
    (hi : i ∈ D \ M) (base : Base M i p) (d : Dir) : corner B d ≠ p := by
  rintro rfl
  have a := (frame_carriers B D E d).1
  have b := (base_carriers c.diagram c.spines hi base E).1
  cases carrier_unique c.diagram a b

private theorem stop_not_base (c : Plan B D M E F L) (hw : w ∈ E)
    (hi : i ∈ D \ M) (base : Base M i p) : stopAt w ≠ p := by
  rintro rfl
  obtain ⟨a,b⟩ := base_carriers c.diagram c.spines hi base E
  exact stop_labels_differ c.diagram c.done.1 hw a b rfl

theorem sector_count (c : Plan B D M E F L) :
    4 * F.card = 4 + 2 * E.ncard + 4 * (D \ M).ncard := by
  obtain ⟨f,hf⟩ := base_coordinates c
  have ef := (drawn_info c.done.1).1
  have bf : (D \ M).Finite := c.diagram.finite.sdiff
  have X : Set.InjOn (frameKey B) Set.univ :=
    fun _ _ _ _ eq => congrArg Prod.snd eq
  have XY : Disjoint (frameKey B '' Set.univ) (stopKey '' (E ×ˢ Set.univ)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨d,_,rfl⟩ ⟨⟨w,_⟩,hw,eq⟩
    exact frame_not_stop c hw.1 d (congrArg Prod.fst eq.symm)
  have XZ : Disjoint (frameKey B '' Set.univ) (baseKey f '' ((D \ M) ×ˢ Set.univ)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨d,_,rfl⟩ ⟨⟨i,_⟩,hi,eq⟩
    exact frame_not_base c hi.1 (hf i hi.1) d (congrArg Prod.fst eq.symm)
  have YZ : Disjoint (stopKey '' (E ×ˢ Set.univ)) (baseKey f '' ((D \ M) ×ˢ Set.univ)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨w,_⟩,hw,rfl⟩ ⟨⟨i,_⟩,hi,eq⟩
    exact stop_not_base c hw.1 hi.1 (hf i hi.1) (congrArg Prod.fst eq.symm)
  have cnt := incidence_count (Set.finite_univ) (ef.prod Set.finite_univ)
    (bf.prod Set.finite_univ) _ _ _ X (stop_key_injective c) (crossing_key_injective c hf)
    XY XZ YZ (all_keys c hf)
  rw [(tile_key_injective c).ncard_image,allCorners,product_count F.finite_toSet,
    Set.ncard_coe_finset,product_count ef,product_count bf] at cnt
  have four : Fintype.card Dir = 4 := by decide
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, four,Fintype.card_bool] at cnt
  omega

theorem tile_excess (c : Plan B D M E F L) (ne : M.Nonempty) :
    F.card + M.ncard = E.ncard + 1 ∧
    (∑ R ∈ F, (mixed (L R) - 2)) + 2 = 2 * M.ncard ∧
    (F.filter (fun R => 2 < mixed (L R))).card + 2 ≤ 2 * M.ncard :=
  count_from_sectors c.diagram c.spines ne c.done F L c.tiles c.labels
    (sector_count c) (mixed_count c)

end Lax610153Proofs
