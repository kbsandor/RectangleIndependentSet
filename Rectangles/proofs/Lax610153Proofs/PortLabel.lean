import Lax610153.Ports
import Lax610153Proofs.SectorTiles
import Lax610153Proofs.Classification

/-!
# Recognizing a marked spine by a parallel side label
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns
open Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms
open Lax610153.Ports

variable {B R : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell} {L : Cell → Labels}
variable {i : Rod} {x : ℝ}

private theorem corner_normal (R : Cell) (d : Dir) (v : Bool) :
    edge (normalAxis R v) (sign d v) = coord (corner R d) v := by
  cases v <;> rfl

private theorem carrier_at_corner (c : Plan B D M E F L) (hr : R ∈ F) (d : Dir) (v : Bool) :
    Carrier B D E (corner R d) v (nameAt (L R) d v) := by
  have t := (c.tiles R).mp hr
  obtain ⟨horizontal, vertical⟩ := corner_carriers t (c.labels R t) d
  cases v
  · exact horizontal
  · exact vertical

private theorem extended_normal {j : Rod} {p : Point} {v : Bool}
    (dir : j.bar.vertical = v) (hp : p ∈ extended j E) : coord p v = j.bar.level := by
  obtain ⟨x, rfl⟩ := extended_line hp
  cases hv : j.bar.vertical <;> simp [along, coord, hv, ← dir]

private theorem not_frame_on_support (h : Diagram B D) (hi : i ∈ D) {p : Point}
    (eq : coord p i.bar.vertical = i.bar.level) :
    ¬ Carrier B D E p i.bar.vertical none := by
  have inside := h.inside i hi (along_mem.mpr ⟨le_rfl, i.bar.length_pos.le⟩)
  cases hv : i.bar.vertical <;>
    simp only [along, coord, Carrier, hv, Bool.false_eq_true, if_false, if_true] at inside eq ⊢
  · rw [eq]
    rintro (lo | hi)
    · exact inside.2.1.ne lo.symm
    · exact inside.2.2.ne hi
  · rw [eq]
    rintro (lo | hi)
    · exact inside.1.1.ne lo.symm
    · exact inside.1.2.ne hi

theorem faces_iff (c : Plan B D M E F L) (hr : R ∈ F) (hi : i ∈ M) :
    Faces R i ↔ ∃ a, nameAt (L R) a i.bar.vertical = some i.label := by
  constructor
  · rintro ⟨a, face⟩
    let d : Dir := if i.bar.vertical then (a, true) else (true, a)
    have sg : sign d i.bar.vertical = a := by
      cases hv : i.bar.vertical <;> simp [sign, d, hv]
    have normal := corner_normal R d i.bar.vertical
    rw [sg, face] at normal
    have carr := carrier_at_corner c hr d i.bar.vertical
    refine ⟨d, ?_⟩
    cases eq : nameAt (L R) d i.bar.vertical with
    | none =>
      rw [eq] at carr
      exact (not_frame_on_support c.diagram (c.spines.sub hi) normal.symm carr).elim
    | some n =>
      rw [eq] at carr
      obtain ⟨j, hj, dir, lab, hit⟩ := carr
      have level := normal.trans (extended_normal dir hit)
      have same : j = i := by
        by_contra diff
        apply no_parallel (c.diagram.generic j hj i (c.spines.sub hi) diff) dir 0 0
        cases hv : i.bar.vertical <;>
          simp [along, hv, dir, level]
      exact congrArg some (same ▸ lab.symm)
  · rintro ⟨d, eq⟩
    have carr := carrier_at_corner c hr d i.bar.vertical
    rw [eq] at carr
    obtain ⟨j, hj, dir, lab, hit⟩ := carr
    have same : j = i := by
      by_cases hM : j ∈ M
      · exact c.spines.labels hM hi lab
      · exact (tooth_direction c.spines ⟨hj, hM⟩ hi lab dir).elim
    subst j
    exact ⟨sign d i.bar.vertical, (corner_normal R d _).trans (extended_normal rfl hit)⟩

theorem box_on_line (h : proper R) (face : Faces R i) (hx : x ∈ spanOf R i.bar.vertical) :
    along i.bar x ∈ boxSet R := by
  obtain ⟨a, he⟩ := face
  have normal : i.bar.level ∈ Set.Icc (normalAxis R i.bar.vertical).lo
      (normalAxis R i.bar.vertical).hi := by
    rw [← he]
    have ordered : (normalAxis R i.bar.vertical).lo ≤ (normalAxis R i.bar.vertical).hi := by
      cases hv : i.bar.vertical
      · exact h.2.le
      · exact h.1.le
    cases a <;> simp [edge, ordered]
  cases hv : i.bar.vertical <;>
    simp only [hv, spanOf, normalAxis, along, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true] at hx normal ⊢
  · exact ⟨hx, normal⟩
  · exact ⟨normal, hx⟩

theorem opposite_edge_bank (h : proper R) (r : positive i R ∨ negative i R)
    (hp : along i.bar x ∈ boxSet R) : Faces R i ∧ x ∈ spanOf R i.bar.vertical := by
  cases hv : i.bar.vertical
  · simp only [along, hv, Bool.false_eq_true, if_false] at hp
    refine ⟨?_, hp.1⟩
    rcases r with pos | neg
    · have lo := pos (x, R.y.lo) ⟨hp.1, le_rfl, h.2.le⟩
      simp only [coord, hv, Bool.false_eq_true, if_false] at lo
      exact ⟨true, by simpa [normalAxis, hv, edge] using le_antisymm hp.2.1 lo⟩
    · have high := neg (x, R.y.hi) ⟨hp.1, h.2.le, le_rfl⟩
      simp only [coord, hv, Bool.false_eq_true, if_false] at high
      exact ⟨false, by simpa [normalAxis, hv, edge] using le_antisymm high hp.2.2⟩
  · simp only [along, hv, if_true] at hp
    refine ⟨?_, hp.2⟩
    rcases r with pos | neg
    · have lo := pos (R.x.lo, x) ⟨⟨le_rfl, h.1.le⟩, hp.2⟩
      simp only [coord, hv, if_true] at lo
      exact ⟨true, by simpa [normalAxis, hv, edge] using le_antisymm hp.1.1 lo⟩
    · have high := neg (R.x.hi, x) ⟨⟨h.1.le, le_rfl⟩, hp.2⟩
      simp only [coord, hv, if_true] at high
      exact ⟨false, by simpa [normalAxis, hv, edge] using le_antisymm high hp.1.2⟩

end Lax610153Proofs
