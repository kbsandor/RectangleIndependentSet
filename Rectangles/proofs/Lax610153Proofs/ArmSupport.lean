import Lax610153Proofs.AreaInside
import Lax610153Proofs.FollowBanks
import Lax610153Proofs.ArmUnique
import Lax610153Proofs.PortBase
import Lax610153Proofs.AffectedCount

/-!
# All but linearly many arms lie strictly inside their group

A point of the original arm, including its old tip, has a wall branch
in each axial direction. The extension was strict. Consequently every
tile incident with that point is on one of the two tracked banks.
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}
variable {C : Set Cell} {x t : ℝ}

theorem in_plan (c : Plan B D M E F L) (hw : w ∈ E) : w.tip.rod ∈ D :=
  (drawn_info c.done.1).2.1 (Set.mem_image_of_mem _ hw)

theorem block_sub (c : Plan B D M E F L) (hc : C ∈ blocks F L (good B M E L F)) :
    C ⊆ (F : Set Cell) := by
  rw [← (grouped_tiling c).partition]
  exact Set.subset_sUnion_of_mem hc

theorem banks_support (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ blocks F L (good B M E L F)) (hw : w ∈ E) (iw : w.tip.rod ∉ M)
    (bx : AtBase M w.tip.rod x)
    (all : ∀ a, ∀ t ∈ PathTo x (tipCoord w.tip) w.tip.high,
      ∀ R ∈ F, BankTile R (along w.tip.rod.bar t) w.tip.rod.bar.vertical a → R ∈ C) :
    supported w.tip x (area C) := by
  have hx := arm_base_inside c hw iw bx
  have sub := block_sub c hc
  constructor
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨rt,last⟩ := arm_route w hx ht
    obtain ⟨inside,both⟩ := route_body c.diagram c.done.1 hw hx rt last
    refine area_inside c inside ?_
    intro R hr hp
    obtain ⟨a,side⟩ := through_bank ((c.tiles R).mp hr) hp both
    exact all a t ht R hr side
  · refine support_base c (F.finite_toSet.subset sub) sub ⟨in_plan c hw,iw⟩ bx hx
      (open_group_clear c ne hc) ?_
    intro a t ht
    obtain ⟨R,hr,side⟩ := route_cover c hw hx (arm_route w hx ht).1 a
    exact ⟨R,all a t ht R hr side,side⟩

theorem arm_supported (c : Plan B D M E F L) (ne : M.Nonempty)
    (hw : w ∈ E) (iw : w.tip.rod ∉ M)
    (clean : w.tip.rod ∉ affected D M ((F : Set Cell) \ good B M E L F)) :
    ∃ x, AtBase M w.tip.rod x ∧ ∃ C ∈ chains (good B M E L F) (Join L),
      supported w.tip x (area C) := by
  have hi : w.tip.rod ∈ D \ M := ⟨in_plan c hw,iw⟩
  obtain ⟨x,hx,bx⟩ := tooth_base_coord c.diagram c.spines hi
  obtain ⟨C,hc,all⟩ := follow_banks c hw hi hx bx clean
  exact ⟨x,bx,C,hc,banks_support c ne (Or.inl hc) hw iw bx
    (fun a t ht => all a t (arm_route w hx ht).1)⟩

theorem missed_bound (c : Plan B D M E F L) (ne : M.Nonempty) :
    (missed M E (blocks F L (good B M E L F))).ncard ≤ 64 * M.ncard := by
  let K := (F : Set Cell) \ good B M E L F
  have fin : K.Finite := F.finite_toSet.sdiff
  have cost := affected_tip_count (M := M) c.diagram c.done.1 fin
  have sub : missed M E (blocks F L (good B M E L F)) ⊆
      {w ∈ E | w.tip.rod ∈ affected D M K} := by
    rintro w ⟨hw,iw,miss⟩
    refine ⟨hw,?_⟩
    by_contra safe
    obtain ⟨x,bx,C,hc,held⟩ := arm_supported c ne hw iw safe
    exact miss ⟨x,bx,C,Or.inl hc,held⟩
  have bounds : K.ncard ≤ 8 * M.ncard := set_aside_bound c ne
  exact (Set.ncard_le_ncard sub ((drawn_info c.done.1).1.sep _)).trans (cost.trans (by omega))

end Lax610153Proofs
