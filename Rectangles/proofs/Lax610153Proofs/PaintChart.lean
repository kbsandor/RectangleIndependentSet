import Lax610153.StripPolicy
import Lax610153Proofs.DomainCharts

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Orientation Lax610153.Predecessor Lax610153.Versions Lax610153.StripPolicy

private theorem chart_colors {D : Set Tick} {P : Lax610153.Walks.System}
    {G : Set (Set Tick)} {N : ℕ} (h : Charts D P G) (count : G.ncard ≤ N) :
    ∃ f, ColorsWithin D P N G.ncard f := by
  classical
  let := h.finite.fintype
  have fits : Fintype.card ↥G ≤ Fintype.card (Fin (N + 1)) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Fintype.card_fin]
    omega
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le fits
  have member (x : Tick) (hx : x ∈ D) : ∃ I : ↥G, x ∈ I.val := by
    rw [← h.union] at hx
    obtain ⟨I, hI, hxI⟩ := Set.mem_sUnion.mp hx
    exact ⟨⟨I, hI⟩, hxI⟩
  have unique {I J : ↥G} {x : Tick} (hx : x ∈ I.val) (hy : x ∈ J.val) : I = J := by
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (h.apart I.property J.property ne) hx hy
  let label (x : Tick) : Fin (N + 1) :=
    if hx : x ∈ D then code (member x hx).choose else 0
  have codeOn (I : ↥G) (x : Tick) (hx : x ∈ I.val) : label x = code I := by
    have hxD : x ∈ D := h.union ▸ Set.mem_sUnion.mpr ⟨I.val, I.property, hx⟩
    dsimp only [label]
    rw [dif_pos hxD]
    exact congrArg code (unique (member x hxD).choose_spec hx)
  refine ⟨label, G, h, le_rfl, ?_, ?_⟩
  · intro I hI x hx y hy
    exact (codeOn ⟨I, hI⟩ x hx).trans (codeOn ⟨I, hI⟩ y hy).symm
  · intro x hx y hy same
    simp only [label, dif_pos hx, dif_pos hy] at same
    have eq := code.injective same
    exact ⟨(member x hx).choose.val, (member x hx).choose.property,
      (member x hx).choose_spec, eq.symm ▸ (member y hy).choose_spec⟩

theorem paint_local {B : Cell} {A : Source B} {m s N : ℕ} (r : Record A m s)
    (cost : 96 * r.D.ncard + 6 * A.U.ncard ≤ N) :
    ColorsWithin (states r) r.P N (96 * r.D.ncard + 6 * A.U.ncard) (paint (states r) r.P N) := by
  classical
  obtain ⟨G, chart, count⟩ := common_charts r
  have colored := chart_colors chart (count.trans cost)
  have e : ∃ z, ∃ f, ColorsWithin (states r) r.P N z f := ⟨_,colored⟩
  rw [paint, dif_pos e]
  obtain ⟨F,hf,n,h⟩ := (Nat.find_spec e).choose_spec
  exact ⟨F,hf,n.trans ((Nat.find_min' e colored).trans count),h⟩

theorem paint_chart {B : Cell} {A : Source B} {m s N : ℕ} (r : Record A m s)
    (cost : 96 * r.D.ncard + 6 * A.U.ncard ≤ N) :
    Colors (states r) r.P N (paint (states r) r.P N) := by
  obtain ⟨F,hf,n,h⟩ := paint_local r cost
  exact ⟨F,hf,n.trans cost,h⟩

theorem color_fine {D : Set Tick} {P : Lax610153.Walks.System} {N : ℕ}
    {f : Tick → Fin (N + 1)} (h : Colors D P N f) {x y : Tick}
    (a : x ∈ D) (b : y ∈ D) (eq : f x = f y) : sameCopy x y := by
  obtain ⟨G, chart, _, _, fine⟩ := h
  obtain ⟨I, hI, hx, hy⟩ := fine x a y b eq
  exact (chart.band I hI).fixed x hx y hy

end Lax610153Proofs
