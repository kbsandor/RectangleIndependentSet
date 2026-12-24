import Lax610153.Fragments
import Lax610153Proofs.BaseSectors
import Lax610153Proofs.BankConnect

/-!
# A supported arm has its base on a spine boundary
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns
open Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks
open Lax610153.Arms Lax610153.Fragments

variable {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell} {L : Cell → Labels}
variable {C : Set Cell} {w : Stroke} {x : ℝ}

private theorem base_in_path_closure {e : Tip} (hx : x ∈ Set.Ioo e.rod.bar.lo e.rod.bar.hi) :
    x ∈ closure (PathTo x (tipCoord e) e.high) := by
  cases dir : e.high
  · simp only [PathTo, tipCoord, dir, Bool.false_eq_true, if_false, closure_Ico hx.1.ne]
    exact ⟨hx.1.le, le_rfl⟩
  · simp only [PathTo, tipCoord, dir, if_true, closure_Ioc hx.2.ne]
    exact ⟨le_rfl, hx.2.le⟩

private theorem inward_step (I : Interval ℝ) (a : Bool) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (I.hi - I.lo)) :
    offset (edge I a) t a ∈ Set.Icc I.lo I.hi := by
  obtain ⟨h₀, h₁⟩ := ht
  cases a <;> simp only [offset, edge, Bool.false_eq_true, if_false, if_true] <;>
    exact ⟨by linarith, by linarith⟩

private theorem bank_branch {R : Cell} {i : Rod} {a : Bool} (size : proper R)
    (h : BankTile R (along i.bar x) i.bar.vertical a) :
    Branch (boxSet R) (along i.bar x) (!i.bar.vertical) a := by
  obtain ⟨hr, edge_eq⟩ := h
  cases dir : i.bar.vertical <;>
    simp only [normalAxis, coord, along, dir, Bool.false_eq_true, if_false, if_true] at hr edge_eq
  · refine ⟨R.y.hi - R.y.lo, sub_pos.mpr size.2, fun t ht => ?_⟩
    simp only [along, shift, dir, Bool.false_eq_true, if_false, Bool.not_false, if_true]
    exact ⟨hr.1, edge_eq ▸ inward_step R.y a ht⟩
  · refine ⟨R.x.hi - R.x.lo, sub_pos.mpr size.1, fun t ht => ?_⟩
    simp only [along, shift, dir, Bool.not_true, if_true, Bool.false_eq_true, if_false]
    exact ⟨edge_eq ▸ inward_step R.x a ht, hr.2⟩

theorem support_base (c : Plan B D M E F L) (fin : C.Finite) (sub : C ⊆ (F : Set Cell))
    (hi : w.tip.rod ∈ D \ M) (bx : AtBase M w.tip.rod x)
    (hx : x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi)
    (clear : Disjoint (interior (area C)) (drawing M))
    (sides : ∀ a : Bool, ∀ t ∈ PathTo x (tipCoord w.tip) w.tip.high,
      ∃ R ∈ C, BankTile R (along w.tip.rod.bar t) w.tip.rod.bar.vertical a) :
    ∀ a : Bool, Branch (frontier (area C)) (along w.tip.rod.bar x) (!w.tip.rod.bar.vertical) a := by
  intro a
  let S : Set ℝ := ⋃ R ∈ C, {y : ℝ | BankTile R (along w.tip.rod.bar y) w.tip.rod.bar.vertical a}
  have closed : IsClosed S := fin.isClosed_biUnion fun R _ => bank_closed R w.tip.rod a
  have cover : PathTo x (tipCoord w.tip) w.tip.high ⊆ S := by
    intro t ht
    obtain ⟨R, hR, bank⟩ := sides a t ht
    exact Set.mem_iUnion₂.mpr ⟨R, hR, bank⟩
  have inS := closure_minimal cover closed (base_in_path_closure hx)
  obtain ⟨R, hR, bank⟩ := Set.mem_iUnion₂.mp inS
  obtain ⟨u, upos, across⟩ := bank_branch ((c.tiles R).mp (sub hR)).size bank
  obtain ⟨_, k, hk, same, pointOnSpine⟩ := bx
  obtain ⟨z, _, spinePoint⟩ := on_rod pointOnSpine
  have dir := tooth_direction c.spines hi hk same
  have zval : z = w.tip.rod.bar.level :=
    (along_cross spinePoint).resolve_left (fun line => dir line.1)
  have zinside : z ∈ Set.Ioo k.bar.lo k.bar.hi :=
    zval.symm ▸ c.diagram.base k (c.spines.sub hk) w.tip.rod hi.1 same.symm dir.symm
  have sdir : k.bar.vertical = !w.tip.rod.bar.vertical := by
    cases v : w.tip.rod.bar.vertical <;> cases q : k.bar.vertical <;> simp_all
  have spine : Branch (drawing M) (along w.tip.rod.bar x) (!w.tip.rod.bar.vertical) a := by
    rw [← spinePoint, ← sdir]
    exact branch_from_bar zinside (fun _ h => Set.mem_iUnion₂.mpr ⟨k, hk, h⟩) a
  obtain ⟨v, vpos, alongSpine⟩ := spine
  refine ⟨min u v, lt_min upos vpos, ?_⟩
  intro t ht
  have inArea : shift (along w.tip.rod.bar x) (!w.tip.rod.bar.vertical) a t ∈ area C :=
    Set.mem_iUnion₂.mpr ⟨R, hR, across t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩
  have onSpine := alongSpine t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  exact ⟨subset_closure inArea, fun interiorPoint => Set.disjoint_left.mp clear interiorPoint onSpine⟩

end Lax610153Proofs
