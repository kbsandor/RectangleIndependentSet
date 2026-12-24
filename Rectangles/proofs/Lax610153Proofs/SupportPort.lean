import Lax610153.Ports
import Lax610153Proofs.PortLabel
import Lax610153Proofs.ArmSupport

/-!
# Supported arms meet the interior of a port on their spine
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns
open Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks
open Lax610153.Arms Lax610153.Fragments Lax610153.Ports

variable {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell} {L : Cell → Labels}
variable {C : Set Cell} {w : Stroke} {x : ℝ}

private theorem shift_along_rod (s : Segment) (t u : ℝ) (a : Bool) :
    shift (along s t) s.vertical a u = along s (offset t u a) := by
  cases direc : s.vertical <;> simp [shift, along, direc]

theorem supported_at_port (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hw : w ∈ E) (iw : w.tip.rod ∉ M)
    (bx : AtBase M w.tip.rod x) (hold : supported w.tip x (area C)) : atPort C M w x := by
  have sub := block_sub c (Or.inl hc)
  have closed : IsClosed (area C) :=
    (F.finite_toSet.subset sub).isClosed_biUnion fun _ _ => isClosed_Icc.prod isClosed_Icc
  have inArea {p : Point} (hp : p ∈ frontier (area C)) : p ∈ area C := by
    simpa only [closed.closure_eq] using frontier_subset_closure hp
  let p := along w.tip.rod.bar x
  let t := w.tip.rod.bar.level
  have pArea : p ∈ area C := by
    obtain ⟨u, upos, branch⟩ := hold.2 true
    have atZero := branch 0 ⟨le_rfl, upos.le⟩
    exact inArea (by simpa [p, shift, offset] using atZero)
  have hi : w.tip.rod ∈ D \ M := ⟨in_plan c hw, iw⟩
  have base := bx
  obtain ⟨_, k, hk, same, pb⟩ := bx
  obtain ⟨z, _, eqz⟩ := on_rod pb
  have dir := tooth_direction c.spines hi hk same
  have zval : z = t := (along_cross eqz).resolve_left (fun line => dir line.1)
  have eqPoint : p = along k.bar t := eqz.symm.trans (congrArg (along k.bar) zval)
  obtain ⟨R, hR, pR⟩ := Set.mem_iUnion₂.mp pArea
  have both (a : Bool) : Branch (walls B D E) p k.bar.vertical a := by
    cases hv : k.bar.vertical
    · exact (base_sector c.diagram c.spines hi base E (a, true)).1
    · exact (base_sector c.diagram c.spines hi base E (true, a)).2
  have tr := (c.tiles R).mp (sub hR)
  obtain ⟨a, bank⟩ := through_bank tr pR both
  have face : Faces R k := by
    rw [eqPoint] at bank
    exact bank_faces bank
  obtain ⟨d, label⟩ := (faces_iff c (sub hR) hk).mp face
  have someLabel : some k.label ∈ labelsOf (L R) := by
    refine ⟨d, ?_⟩
    cases hv : k.bar.vertical <;> simp only [nameAt, hv, Bool.false_eq_true, if_false, if_true] at label
    · exact Or.inl label.symm
    · exact Or.inr label.symm
  have bankSide := chain_bank c ne hc hk hR someLabel
  have atLine (y : ℝ) (hy : along k.bar y ∈ area C) : y ∈ port C k := by
    obtain ⟨Q, hQ, hyQ⟩ := Set.mem_iUnion₂.mp hy
    have split : positive k Q ∨ negative k Q := bankSide.imp (fun h => h Q hQ) (fun h => h Q hQ)
    obtain ⟨face, span⟩ := opposite_edge_bank ((c.tiles Q).mp (sub hQ)).size split hyQ
    exact ⟨Q, hQ, face, span⟩
  have spineDir : k.bar.vertical = !w.tip.rod.bar.vertical := by
    cases v : w.tip.rod.bar.vertical <;> cases q : k.bar.vertical <;> simp_all
  have frontierBranch (a : Bool) : Branch (frontier (area C)) (along k.bar t) k.bar.vertical a := by
    rw [← eqPoint, spineDir]
    exact hold.2 a
  obtain ⟨u, upos, left⟩ := frontierBranch false
  obtain ⟨v, vpos, right⟩ := frontierBranch true
  have interval : Set.Ioo (t - u) (t + v) ⊆ port C k := by
    intro y hy
    by_cases ht : t ≤ y
    · have step := right (y - t) ⟨sub_nonneg.mpr ht, by linarith [hy.2]⟩
      rw [shift_along_rod, show offset t (y - t) true = y by simp [offset]] at step
      exact atLine y (inArea step)
    · have step := left (t - y) ⟨sub_nonneg.mpr (le_of_not_ge ht), by linarith [hy.1]⟩
      rw [shift_along_rod, show offset t (t - y) false = y by simp [offset]] at step
      exact atLine y (inArea step)
  have tInterior : t ∈ interior (port C k) :=
    interior_maximal interval isOpen_Ioo ⟨sub_lt_self _ upos, lt_add_of_pos_right _ vpos⟩
  exact ⟨k, ⟨hk, ⟨t, interior_subset tInterior⟩⟩, same.symm, tInterior, eqPoint⟩

end Lax610153Proofs
