import Lax610153Proofs.UpdateTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Regions Lax610153.Extensions
open Lax610153.Groups Lax610153.Patterns Lax610153.Panels Lax610153.Banks
open Lax610153.Ports Lax610153.Transfer Lax610153.Subdivision

private theorem point_on_panel_port {B : Cell} {N : Layout B} {C : Set Cell} {i : Rod}
    (hc : C ∈ N.U) (hi : i ∈ N.P C) :
    ∃ R ∈ C, ∃ x, along i.bar x ∈ boxSet R := by
  obtain ⟨_, ⟨l, r, lr, eq⟩, _, _⟩ := N.til.portData C hc i hi
  have atStart : l ∈ port C i := by
    rw [eq]
    exact ⟨le_rfl, lr.le⟩
  obtain ⟨R, hr, face, span⟩ := atStart
  have hF : R ∈ N.F := by
    change R ∈ (N.F : Set Cell)
    rw [← N.til.tiling.partition]
    exact Set.mem_sUnion_of_mem hr hc
  exact ⟨R, hr, l, box_on_line ((N.plan.tiles R).mp hF).size face span⟩

private theorem support_normal (s : Segment) (x : ℝ) :
    coord (along s x) s.vertical = s.level := by
  cases v : s.vertical <;> simp [along, coord, v]

theorem parallel_banks {B : Cell} {N : Layout B} {C : Set Cell} {i j : Rod}
    (hc : C ∈ N.U) (hi : i ∈ N.P C) (hj : j ∈ N.P C) (ne : i ≠ j)
    (axis : i.bar.vertical = j.bar.vertical) : (physical (C,i)).2 ≠ (physical (C,j)).2 := by
  classical
  intro same
  change decide (∀ R ∈ C, positive i R) = decide (∀ R ∈ C, positive j R) at same
  have pos_iff : (∀ R ∈ C, positive i R) ↔ ∀ R ∈ C, positive j R := by
    constructor
    · intro pos
      apply of_decide_eq_true
      rw [← same]
      exact decide_eq_true pos
    · intro pos
      apply of_decide_eq_true
      rw [same]
      exact decide_eq_true pos
  obtain ⟨R, hR, x, hx⟩ := point_on_panel_port hc hi
  obtain ⟨Q, hQ, y, hy⟩ := point_on_panel_port hc hj
  have ix : coord (along i.bar x) j.bar.vertical = i.bar.level :=
    axis ▸ support_normal i.bar x
  have jy : coord (along j.bar y) i.bar.vertical = j.bar.level :=
    axis.symm ▸ support_normal j.bar y
  obtain ⟨im, _, ibank, _⟩ := N.til.portData C hc i hi
  obtain ⟨jm, _, jbank, _⟩ := N.til.portData C hc j hj
  have levels : i.bar.level = j.bar.level := by
    by_cases pos : ∀ R ∈ C, positive i R
    · exact le_antisymm (jy ▸ pos Q hQ _ hy) (ix ▸ pos_iff.mp pos R hR _ hx)
    · have ineg := ibank.resolve_left pos
      have jneg := jbank.resolve_left (fun jp => pos (pos_iff.mpr jp))
      exact le_antisymm (ix ▸ jneg R hR _ hx) (jy ▸ ineg Q hQ _ hy)
  have common : along i.bar 0 = along j.bar 0 := by
    cases v : j.bar.vertical <;> simp [along, axis, v, levels]
  exact no_parallel
    (N.plan.diagram.generic i (N.plan.spines.sub im) j (N.plan.spines.sub jm) ne) axis 0 0 common

end Lax610153Proofs
