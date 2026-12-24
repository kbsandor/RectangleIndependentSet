import Lax610153.Ports
import Lax610153Proofs.PortLabel
import Lax610153Proofs.ArmSupport

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Lines Lax610153.Tiling Lax610153.Mixed
open Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Atlas
open Lax610153.Patterns Lax610153.Panels Lax610153.Orders Lax610153.Banks
open Lax610153.Arms Lax610153.Ports

private theorem labelled_axis_side {B R : Cell} {D : Set Rod} {E : Set Stroke}
    {l : Labels} {size : proper R} (h : labelled B D E R size l) (d : Dir) (v : Bool)
    (tangent : (normalAxis R (!v)).lo < (normalAxis R (!v)).hi) :
    carries B D E ⟨v, (normalAxis R (!v)).lo, (normalAxis R (!v)).hi,
      edge (normalAxis R v) (sign d v), tangent⟩ (nameAt l d v) := by
  obtain ⟨south, east, north, west⟩ := h
  obtain ⟨dx, dy⟩ := d
  cases v
  · cases dy
    · exact north
    · exact south
  · cases dx
    · exact east
    · exact west

private theorem line_not_interior {C : Set Cell} {i : Rod} {p : Point}
    (bank : (∀ R ∈ C, positive i R) ∨ (∀ R ∈ C, negative i R))
    (level : coord p i.bar.vertical = i.bar.level) : p ∉ interior (area C) := by
  have projection : IsOpenMap (fun q : Point => coord q i.bar.vertical) := by
    cases hv : i.bar.vertical
    · simpa [coord, hv] using (isOpenMap_snd : IsOpenMap (@Prod.snd ℝ ℝ))
    · simpa [coord, hv] using (isOpenMap_fst : IsOpenMap (@Prod.fst ℝ ℝ))
  intro hp
  rcases bank with pos | neg
  · have bound : area C ⊆ (fun q => coord q i.bar.vertical) ⁻¹' Set.Ici i.bar.level := by
      intro q hq
      obtain ⟨R, hR, hqR⟩ := Set.mem_iUnion₂.mp hq
      exact pos R hR q hqR
    have h := projection.interior_preimage_subset_preimage_interior (interior_mono bound hp)
    rw [interior_Ici] at h
    exact (ne_of_gt (show i.bar.level < coord p i.bar.vertical from h)) level
  · have bound : area C ⊆ (fun q => coord q i.bar.vertical) ⁻¹' Set.Iic i.bar.level := by
      intro q hq
      obtain ⟨R, hR, hqR⟩ := Set.mem_iUnion₂.mp hq
      exact neg R hR q hqR
    have h := projection.interior_preimage_subset_preimage_interior (interior_mono bound hp)
    rw [interior_Iic] at h
    exact (ne_of_lt (show coord p i.bar.vertical < i.bar.level from h)) level

/-- Every port point is on the panel frontier and on the extended marked spine. -/
theorem port_frontier {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
    {L : Cell → Labels} {C : Set Cell} {i : Rod} (c : Plan B D M E F L)
    (ne : M.Nonempty) (hc : C ∈ chains (good B M E L F) (Join L)) (hi : i ∈ M)
    {t : ℝ} (ht : t ∈ port C i) :
    along i.bar t ∈ frontier (area C) ∧ along i.bar t ∈ extended i E := by
  obtain ⟨R, hRC, face, span⟩ := ht
  have hr := block_sub c (Or.inl hc) hRC
  have tr := (c.tiles R).mp hr
  obtain ⟨d, lab⟩ := (faces_iff c hr hi).mp face
  have inLabels : some i.label ∈ labelsOf (L R) := by
    refine ⟨d, ?_⟩
    cases hv : i.bar.vertical
    · exact Or.inl (by simpa [nameAt, hv] using lab.symm)
    · exact Or.inr (by simpa [nameAt, hv] using lab.symm)
  have bank := chain_bank c ne hc hi hRC inLabels
  have mem : along i.bar t ∈ area C := Set.mem_iUnion₂.mpr ⟨R, hRC, box_on_line tr.size face span⟩
  have level : coord (along i.bar t) i.bar.vertical = i.bar.level := by
    cases hv : i.bar.vertical <;> simp [coord, along, hv]
  refine ⟨⟨subset_closure mem, line_not_interior bank level⟩, ?_⟩
  have tangent : (normalAxis R (!i.bar.vertical)).lo < (normalAxis R (!i.bar.vertical)).hi := by
    cases hv : i.bar.vertical
    · exact tr.size.1
    · exact tr.size.2
  let s : Segment := ⟨i.bar.vertical, (normalAxis R (!i.bar.vertical)).lo,
    (normalAxis R (!i.bar.vertical)).hi, edge (normalAxis R i.bar.vertical) (sign d i.bar.vertical),
    tangent⟩
  have carriesSide : carries B D E s (some i.label) :=
    lab ▸ labelled_axis_side (c.labels R tr) d i.bar.vertical tangent
  obtain ⟨_, j, hj, jl, line, extSide⟩ := carriesSide
  have same : j = i := by
    by_cases hM : j ∈ M
    · exact c.spines.labels hM hi jl
    · exact (tooth_direction c.spines ⟨hj, hM⟩ hi jl line.1).elim
  subst j
  have onSide : along i.bar t = along s t := by
    cases hv : s.vertical <;> simp [along, line.1, line.2, hv]
  exact extSide (onSide.symm ▸ along_mem.mpr span)

end Lax610153Proofs
