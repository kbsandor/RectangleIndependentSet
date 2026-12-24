import Lax610153Proofs.ChildBanks
import Lax610153Proofs.ChildSupport
import Lax610153Proofs.ArmCoordinates

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Spines Lax610153.Regions Lax610153.Extensions
open Lax610153.Sectors Lax610153.Groups Lax610153.Panels Lax610153.Banks Lax610153.Arms
open Lax610153.Ports Lax610153.PanelLemma Lax610153.Sweeps Lax610153.Subdivision
open Lax610153.Children

variable {B : Cell} {A : Source B} {N : Layout B} {G : Family A N} {C : Set Cell}
variable {i : Rod} {w : Stroke} {x : ℝ}

private theorem port_iff_on_area {C : Set Cell} {i : Rod} {t : ℝ}
    (size : ∀ R ∈ C, proper R)
    (side : (∀ R ∈ C, positive i R) ∨ (∀ R ∈ C, negative i R)) :
    t ∈ port C i ↔ along i.bar t ∈ area C := by
  constructor
  · rintro ⟨R, hr, face, span⟩
    exact Set.mem_iUnion₂.mpr ⟨R, hr, box_on_line (size R hr) face span⟩
  · intro h
    obtain ⟨R, hr, hR⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨face, span⟩ := opposite_edge_bank (size R hr)
      (side.imp (fun p => p R hr) (fun n => n R hr)) hR
    exact ⟨R, hr, face, span⟩

private theorem branch_along (s : Segment) (t u : ℝ) (a : Bool) :
    shift (along s t) s.vertical a u = along s (offset t u a) := by
  cases hs : s.vertical <;> simp [shift, along, hs]

theorem child_ports (hc : C ∈ G.U) (hi : i ∈ G.ports C) :
    G.bases (C, i) ⊆ interior (port C i) ∧
    port C i ⊆ port (G.host C) i ∧
    ∀ t ∈ port C i, along i.bar t ∈ frontier (area C) := by
  have hk := G.parent C hc
  have contained := child_subset hc
  have size := (G.boxes C hc).2.2.1
  obtain ⟨_, _, bank, hostFrontier⟩ := N.til.portData (G.host C) hk i hi.1
  have hostSub : G.host C ⊆ (N.F : Set Cell) := by
    rw [← N.til.tiling.partition]
    exact Set.subset_sUnion_of_mem hk
  have hostSize (R : Cell) (hr : R ∈ G.host C) : proper R :=
    ((N.plan.tiles R).mp (hostSub hr)).size
  have inherit (W : Region) (bound : ∀ R ∈ G.host C, boxSet R ⊆ W) :
      ∀ R ∈ C, boxSet R ⊆ W := by
    intro R hr p hp
    obtain ⟨Q, hQ, hq⟩ := Set.mem_iUnion₂.mp (contained (Set.mem_iUnion₂.mpr ⟨R, hr, hp⟩))
    exact bound Q hQ hq
  have childBank : (∀ R ∈ C, positive i R) ∨ (∀ R ∈ C, negative i R) :=
    bank.imp (inherit {p | i.bar.level ≤ Lax610153.Patterns.coord p i.bar.vertical})
      (inherit {p | Lax610153.Patterns.coord p i.bar.vertical ≤ i.bar.level})
  have included : port C i ⊆ port (G.host C) i := fun _ ht =>
    (port_iff_on_area hostSize bank).mpr (contained ((port_iff_on_area size childBank).mp ht))
  refine ⟨?_, included, ?_⟩
  · rintro _ ⟨w, ⟨hw, label⟩, rfl⟩
    have inHost := ((G.ready C hc).assigned hw).1
    obtain ⟨dir, base, held⟩ := held_base hk inHost hi.1 label
    obtain ⟨j, hj, jl, _, line⟩ :=
      N.til.bases w inHost.1 inHost.2.1 i.bar.level base (G.host C) hk held
    have same : j = i := N.plan.spines.labels
      (N.til.portData _ hk _ hj).1 (N.til.portData _ hk _ hi.1).1 (jl.trans label.symm)
    subst j
    have alongSpine (a : Bool) : Branch (frontier (area C)) (along i.bar w.tip.rod.bar.level)
        i.bar.vertical a := by
      rw [← line, ← dir]
      exact (child_support hc hw base).2 a
    have closed : IsClosed (area C) :=
      (G.boxes C hc).1.isClosed_biUnion fun _ _ => isClosed_Icc.prod isClosed_Icc
    let t := w.tip.rod.bar.level
    have onPort {y : ℝ} (front : along i.bar y ∈ frontier (area C)) : y ∈ port C i := by
      apply (port_iff_on_area size childBank).mpr
      simpa only [closed.closure_eq] using frontier_subset_closure front
    obtain ⟨l, hl, left⟩ := alongSpine false
    obtain ⟨r, hr, right⟩ := alongSpine true
    have room : Set.Ioo (t - l) (t + r) ⊆ port C i := by
      intro y hy
      by_cases ty : t ≤ y
      · have h := right (y - t) ⟨sub_nonneg.mpr ty, by linarith [hy.2]⟩
        rw [branch_along, show offset t (y - t) true = y by simp [offset]] at h
        exact onPort h
      · have h := left (t - y) ⟨sub_nonneg.mpr (le_of_not_ge ty), by linarith [hy.1]⟩
        rw [branch_along, show offset t (t - y) false = y by simp [offset]] at h
        exact onPort h
    exact interior_maximal room isOpen_Ioo ⟨sub_lt_self _ hl, lt_add_of_pos_right _ hr⟩
  · intro t ht
    exact ⟨subset_closure ((port_iff_on_area size childBank).mp ht),
      fun hp => (hostFrontier t (included ht)).1.2 (interior_mono contained hp)⟩

theorem assigned_iff (hc : C ∈ G.U) (hw : w ∈ N.E) (iw : w.tip.rod ∉ N.M)
    (bx : AtBase N.M w.tip.rod x) :
    w ∈ (G.part C).arms ↔ supported w.tip x (area C) ∧
      ∃ i ∈ G.ports C, i.label = w.tip.rod.label ∧
        w.tip.rod.bar.level ∈ interior (port C i) ∧
        along w.tip.rod.bar x = along i.bar w.tip.rod.bar.level := by
  have hk := G.parent C hc
  constructor
  · intro assigned
    obtain ⟨_, _, y, by', held⟩ := ((G.ready C hc).assigned assigned).1
    have same := (base_unique N.plan.diagram N.plan.spines
      (show w.tip.rod ∈ N.D \ N.M from ⟨in_plan N.plan hw, iw⟩)).unique by' bx
    have xy := along_injective w.tip.rod.bar same
    subst y
    obtain ⟨j, hj, label, _, line⟩ := N.til.bases w hw iw x bx (G.host C) hk held
    have hj' : j ∈ G.ports C := ⟨hj, w, assigned, label⟩
    exact ⟨child_support hc assigned bx, j, hj', label,
      (child_ports hc hj').1 ⟨w, ⟨assigned, label⟩, rfl⟩, line⟩
  · rintro ⟨held, j, hj, label, portMid, line⟩
    have heldHost := (support_iff_port N.plan N.til hw iw bx hk).mpr
      ⟨held.1.trans (interior_mono (child_subset hc)), j, hj.1, label,
        interior_mono (child_ports hc hj).2.1 portMid, line⟩
    have tip := tip_in_arm w.tip (arm_base_inside N.plan hw iw bx)
    exact assigned_inside hc hk ⟨hw, iw, x, bx, heldHost⟩ bx ⟨_, tip, held.1 tip⟩

end Lax610153Proofs
