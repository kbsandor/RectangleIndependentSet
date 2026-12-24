import Lax610153Proofs.ChildPorts
import Lax610153Proofs.OpenBand
import Lax610153Proofs.PortInterval

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Spines Lax610153.Regions Lax610153.Extensions
open Lax610153.Shapes Lax610153.Patterns Lax610153.Groups Lax610153.Sectors
open Lax610153.Panels Lax610153.Banks Lax610153.Ports Lax610153.PanelLemma
open Lax610153.Slices Lax610153.Subdivision Lax610153.Children

private theorem slab_closed_order (v : Bool) (l r b t : ℝ) :
    (slab v l r b t).OrdConnected := by
  have monotone_coord (a : Bool) : Monotone (fun p : Point => coord p a) := by
    cases a
    · exact fun _ _ h => h.2
    · exact fun _ _ h => h.1
  refine ⟨?_⟩
  rintro p ⟨p₁, p₂⟩ q ⟨q₁, q₂⟩ z hz
  exact ⟨Set.ordConnected_Icc.out p₁ q₁ ⟨monotone_coord v hz.1, monotone_coord v hz.2⟩,
    Set.ordConnected_Icc.out p₂ q₂ ⟨monotone_coord (!v) hz.1, monotone_coord (!v) hz.2⟩⟩

private theorem band_closed_order (l r : Point) : (band l r).OrdConnected := by
  refine ⟨?_⟩
  intro p hp q hq z hz
  obtain ⟨px, py, _, _, before⟩ := hp
  obtain ⟨_, _, qx, qy, _⟩ := hq
  exact ⟨px.trans hz.1.1, py.trans hz.1.2, hz.2.1.trans qx, hz.2.2.trans qy,
    before.imp (fun h => ⟨h.1, h.2.trans hz.1.1⟩) (fun h => ⟨h.1, h.2.trans hz.1.2⟩)⟩

private theorem chart_support_order (o : Point) (a : Dir) (s : Segment) :
    Monotone (fun x => chart o a (along s x)) ∨ Antitone (fun x => chart o a (along s x)) := by
  cases hv : s.vertical
  · cases ha : a.1
    · exact Or.inr fun _ _ h =>
        ⟨by simpa [chart, along, rel, hv, ha] using sub_le_sub_left h o.1,
          by simp [chart, along, hv]⟩
    · exact Or.inl fun _ _ h =>
        ⟨by simpa [chart, along, rel, hv, ha] using sub_le_sub_right h o.1,
          by simp [chart, along, hv]⟩
  · cases ha : a.2
    · exact Or.inr fun _ _ h =>
        ⟨by simp [chart, along, hv],
          by simpa [chart, along, rel, hv, ha] using sub_le_sub_left h o.2⟩
    · exact Or.inl fun _ _ h =>
        ⟨by simp [chart, along, hv],
          by simpa [chart, along, rel, hv, ha] using sub_le_sub_right h o.2⟩

private theorem closed_section_order (m : Motion) (s : Segment) :
    ((along s) ⁻¹' m.region).OrdConnected := by
  cases m with
  | flat v l r b t =>
    by_cases bt : b < t
    · have mono : Monotone (along s) := by
        intro x y h
        cases hv : s.vertical
        · exact ⟨by simpa [along, hv] using h, by simp [along, hv]⟩
        · exact ⟨by simp [along, hv], by simpa [along, hv] using h⟩
      simpa only [Motion.region, if_pos bt] using (slab_closed_order v l r b t).preimage_mono mono
    · simp only [Motion.region, if_neg bt, Set.preimage_empty, Set.ordConnected_empty]
  | bent o a l r f =>
    change ((fun x => chart o a (along s x)) ⁻¹' band l r).OrdConnected
    exact (chart_support_order o a s).elim (band_closed_order l r).preimage_mono
      (band_closed_order l r).preimage_anti

/-- Each active child port is a positive closed interval on its marked spine. -/
theorem child_interval {B : Cell} {A : Source B} {N : Layout B} {G : Family A N} {C : Set Cell} {i : Rod}
    (hc : C ∈ G.U) (hi : i ∈ G.ports C) : ∃ l r, l < r ∧ port C i = Set.Icc l r := by
  have hk := G.parent C hc
  have included := child_subset hc
  have boxes := G.boxes C hc
  have hostSide := (N.til.portData (G.host C) hk i hi.1).2.2.1
  have inherit (W : Region) (bound : ∀ R ∈ G.host C, boxSet R ⊆ W) :
      ∀ R ∈ C, boxSet R ⊆ W := by
    intro R hr p hp
    obtain ⟨Q, hQ, hpQ⟩ := Set.mem_iUnion₂.mp
      (included (Set.mem_iUnion₂.mpr ⟨R, hr, hp⟩))
    exact bound Q hQ hpQ
  have side : (∀ R ∈ C, positive i R) ∨ (∀ R ∈ C, negative i R) :=
    hostSide.imp (inherit {p | i.bar.level ≤ coord p i.bar.vertical})
      (inherit {p | coord p i.bar.vertical ≤ i.bar.level})
  have onLine : port C i = (along i.bar) ⁻¹' (G.part C).m.region := by
    rw [← boxes.2.2.2.2]
    ext t
    change t ∈ port C i ↔ along i.bar t ∈ area C
    constructor
    · rintro ⟨R, hr, face, span⟩
      exact Set.mem_iUnion₂.mpr ⟨R, hr, box_on_line (boxes.2.2.1 R hr) face span⟩
    · intro h
      obtain ⟨R, hr, hR⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨face, span⟩ := opposite_edge_bank (boxes.2.2.1 R hr)
        (side.imp (fun p => p R hr) (fun n => n R hr)) hR
      exact ⟨R, hr, face, span⟩
  have active := hi
  obtain ⟨_, w, hw, label⟩ := active
  have nonempty : (port C i).Nonempty :=
    ⟨w.tip.rod.bar.level, interior_subset ((child_ports hc hi).1 ⟨w, ⟨hw, label⟩, rfl⟩)⟩
  have connected : (port C i).OrdConnected := onLine.symm ▸ closed_section_order (G.part C).m i.bar
  exact port_ends boxes.1 boxes.2.2.1 nonempty connected

end Lax610153Proofs
