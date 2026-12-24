import Lax610153Proofs.PanelTheorem
import Lax610153Proofs.ChainExit

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns
open Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms
open Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs

variable {B R : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell} {L : Cell → Labels}

private theorem aligned_axis {A : Set (Option ℕ)} {u v : Bool}
    (no : ¬ HasAxis M A (!v)) (has : HasAxis M A u) : u = v := by
  cases u <;> cases v <;> simp_all

private theorem frame_edge {I J : Interval ℝ} (proper : I.lo < I.hi)
    (low : J.lo ≤ I.lo) (high : I.hi ≤ J.hi) (a : Bool)
    (hit : edge I a = J.lo ∨ edge I a = J.hi) : I.lo = J.lo ∨ I.hi = J.hi := by
  cases a
  · change I.hi = J.lo ∨ I.hi = J.hi at hit
    exact Or.inr (hit.resolve_left (fun eq => proper.not_ge (eq.symm ▸ low)))
  · change I.lo = J.lo ∨ I.lo = J.hi at hit
    exact Or.inl (hit.resolve_right (fun eq => proper.not_ge (eq.symm ▸ high)))

private theorem tile_frame_edge (t : Tile B (walls B D E) R) {d : Dir} {v : Bool}
    (f : Carrier B D E (corner R d) v none) :
    (normalAxis R v).lo = (normalAxis B v).lo ∨
      (normalAxis R v).hi = (normalAxis B v).hi := by
  have low := t.inside (corner_bank t.size (true, true) v).1
  have high := t.inside (corner_bank t.size (false, false) v).1
  apply frame_edge (a := sign d v)
  · cases v
    · exact t.size.2
    · exact t.size.1
  · cases v
    · exact low.2.1
    · exact low.1.1
  · cases v
    · exact high.2.2
    · exact high.1.2
  · cases v <;> exact f

theorem parallel_sides {v : Bool} (c : Plan B D M E F L) (ne : M.Nonempty)
    (hr : R ∈ good B M E L F) (no : ¬ HasAxis M (labelsOf (L R)) (!v)) :
    (∀ d e, MixedAt (L R) d → MixedAt (L R) e → d ≠ e → sign d (!v) ≠ sign e (!v)) ∧
    (∀ i ∈ M, some i.label ∈ labelsOf (L R) → Faces R i) ∧
    (none ∈ labelsOf (L R) → (normalAxis R v).lo = (normalAxis B v).lo ∨
      (normalAxis R v).hi = (normalAxis B v).hi) := by
  have t := (c.tiles R).mp hr.1
  have two := good_two c ne hr
  have law := good_rule c hr
  have diff (d e : Dir) (hd : MixedAt (L R) d) (he : MixedAt (L R) e) (ne' : d ≠ e) :
      sign d (!v) ≠ sign e (!v) := by
    intro eq
    have axis := same_side_axis c.spines t.size law two hd he ne' eq
    exact no ⟨_, (pair_labels two hd).symm ▸ axis⟩
  obtain ⟨d, e, de, mixed, _⟩ := two_changes two
  have hd : MixedAt (L R) d := (mixed d).mpr (Or.inl rfl)
  have he : MixedAt (L R) e := (mixed e).mpr (Or.inr rfl)
  refine ⟨diff, ?_, ?_⟩
  · intro i hi lab
    have ori : i.bar.vertical = v :=
      aligned_axis no ⟨i.bar.level, some i.label, lab, i, hi, rfl, rfl, rfl⟩
    have opp : sign d (!i.bar.vertical) ≠ sign e (!i.bar.vertical) := ori.symm ▸ diff d e hd he de
    exact (faces_iff c hr.1 hi).mpr ((port_pattern c.spines hi t.size law two lab hd he de).mpr opp)
  · intro frame
    obtain ⟨w, hw, stop⟩ := (corner_mixed_iff c hr.1 d).mp hd
    obtain ⟨u, out⟩ := good_outgoing c hr hw stop.symm
    have ownLabel : nameAt (L R) d w.tip.rod.bar.vertical ∈ labelsOf (L R) := by
      refine ⟨d, ?_⟩
      cases w.tip.rod.bar.vertical
      · exact Or.inl rfl
      · exact Or.inr rfl
    have ori : (!w.tip.rod.bar.vertical) = v := aligned_axis no ⟨u, _, ownLabel, out⟩
    have ownNonFrame : nameAt (L R) d w.tip.rod.bar.vertical ≠ none := by
      obtain ⟨j, _, name, _, _⟩ := out
      intro eq
      rw [eq] at name
      simp at name
    have framePair : none ∈ pairAt (L R) d := (pair_labels two hd) ▸ frame
    simp only [pairAt, Set.mem_insert_iff, Set.mem_singleton_iff] at framePair
    have frameName : nameAt (L R) d (!w.tip.rod.bar.vertical) = none := by
      cases hv : w.tip.rod.bar.vertical <;> simp [hv, nameAt] at ownNonFrame ⊢
      · exact (framePair.resolve_left (fun h => ownNonFrame h.symm)).symm
      · exact (framePair.resolve_right (fun h => ownNonFrame h.symm)).symm
    rw [ori] at frameName
    have both := corner_carriers t (c.labels R t) d
    have carr : Carrier B D E (corner R d) v (nameAt (L R) d v) := by
      cases v
      · exact both.1
      · exact both.2
    exact tile_frame_edge t (frameName ▸ carr)

end Lax610153Proofs
