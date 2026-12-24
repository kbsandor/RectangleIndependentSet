import Lax610153.Patterns
import Lax610153Proofs.CornerCarriers
import Lax610153Proofs.FrameSectors

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns

variable {B R : Cell} {M D : Set Rod} {E : Set Stroke}
variable {L : Labels} {d : Dir} {w : Stroke}

private theorem extended_coord {i : Rod} {p : Point} (hp : p ∈ extended i E) :
    i.bar.level = coord p i.bar.vertical := by
  obtain ⟨x, rfl⟩ := extended_line hp
  cases hv : i.bar.vertical <;> simp [coord, along, hv]

private theorem opposite_bool {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

theorem outgoing_tooth (h : Diagram B D) (m : SpinesOf D M) (hist : Drawn B D E)
    (hw : w ∈ E) (tooth : w.tip.rod ∉ M) (t : Tile B (walls B D E) R)
    (lab : labelled B D E R t.size L) (eq : corner R d = stopAt w) :
    (∃ u, spineAt M (nameAt L d w.tip.rod.bar.vertical) (!w.tip.rod.bar.vertical) u) ∧
    ¬ onSpine M R L d w.tip.rod.bar.vertical := by
  have rodMem : w.tip.rod ∈ D := (drawn_info hist).2.1 (Set.mem_image_of_mem _ hw)
  have hit : corner R d ∈ extended w.tip.rod E := by
    rw [eq]
    exact stop_on_line hw
  have wc : Carrier B D E (corner R d) w.tip.rod.bar.vertical (some w.tip.rod.label) :=
    ⟨w.tip.rod, rodMem, rfl, rfl, hit⟩
  have sc : Carrier B D E (corner R d) w.tip.rod.bar.vertical
      (nameAt L d w.tip.rod.bar.vertical) := by
    have both := corner_carriers t lab d
    cases hv : w.tip.rod.bar.vertical
    · exact both.1
    · exact both.2
  have label := carrier_unique h wc sc
  obtain ⟨i, hi, ilab, ident | perp⟩ := m.tooth _ rodMem
  · exact (tooth (ident.symm ▸ hi)).elim
  refine ⟨⟨i.bar.level, i, hi, ?_, opposite_bool perp, rfl⟩, ?_⟩
  · exact (congrArg some ilab.symm).trans label
  · rintro ⟨j, hj, jlab, jdir, _⟩
    have ji := m.labels hj hi ((Option.some.inj (jlab.trans label.symm)).trans ilab)
    exact perp (jdir.symm.trans (congrArg (fun s : Rod => s.bar.vertical) ji))

theorem pure_spine (_h : Diagram B D) (m : SpinesOf D M) (t : Tile B (walls B D E) R)
    (lab : labelled B D E R t.size L) (pure : ¬ MixedAt L d)
    (off : ∀ a, corner R d ≠ corner B a) :
    onSpine M R L d false ∨ onSpine M R L d true := by
  classical
  have same : horizontal L d = vertical L d := not_ne_iff.mp pure
  obtain ⟨hc, vc⟩ := corner_carriers t lab d
  rw [← same] at vc
  cases hl : horizontal L d with
  | none =>
    rw [hl] at hc vc
    exact (off d (frame_at_corner t hc vc)).elim
  | some n =>
    rw [hl] at hc vc
    obtain ⟨i, hi, idir, ilab, ihit⟩ := hc
    obtain ⟨j, hj, jdir, jlab, jhit⟩ := vc
    by_cases im : i ∈ M
    · refine Or.inl ⟨i, im, ?_, idir, ?_⟩
      · exact (congrArg some ilab).trans hl.symm
      · simpa [idir] using extended_coord ihit
    by_cases jm : j ∈ M
    · refine Or.inr ⟨j, jm, ?_, jdir, ?_⟩
      · exact (congrArg some jlab).trans (hl.symm.trans same)
      · simpa [jdir] using extended_coord jhit
    obtain ⟨i', hi', ilab', ident | iperp⟩ := m.tooth i hi
    · exact (im (ident.symm ▸ hi')).elim
    obtain ⟨j', hj', jlab', ident | jperp⟩ := m.tooth j hj
    · exact (jm (ident.symm ▸ hj')).elim
    have sameRod := m.labels hi' hj' (ilab'.symm.trans (ilab.trans (jlab.symm.trans jlab')))
    rw [idir] at iperp
    rw [← sameRod, jdir] at jperp
    cases hv : i'.bar.vertical <;> simp_all

end Lax610153Proofs
