import Lax610153.Pairings
import Lax610153Proofs.TransferHulls

namespace Lax610153Proofs
open Lax610153.Extensions Lax610153.Groups Lax610153.Mixed Lax610153.Atlas
open Lax610153.Ports Lax610153.PanelLemma Lax610153.Transfer Lax610153.Pairings

variable {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell} {L : Cell → Labels}
variable {U : Set (Set Cell)} {P : Set Cell → Set Rod}

theorem twin_hulls (N : Set Rod) (c : Plan B D M E F L) (til : PanelTiling B D M E F U P) :
    ∃ H : Entry × Entry → Set ℝ,
      (∀ z ∈ opposite N U P, Hull (doubleSites M E z) (H z) ∧ H z ⊆ common z) ∧
      (∀ z ∈ opposite N U P, ∀ y ∈ opposite N U P, z.1.2 = y.1.2 → z ≠ y →
        Disjoint (H z) (H y)) := by
  classical
  have port_connected {z : Entry} (hz : z ∈ entries U P) :
      (interior (port z.1 z.2)).OrdConnected := by
    obtain ⟨l, r, _, eq⟩ := (til.portData z.1 hz.1 z.2 hz.2).2.1
    rw [eq, interior_Icc]
    exact Set.ordConnected_Ioo
  have pick (z : Entry × Entry) (hz : z ∈ opposite N U P) :
      ∃ I, Hull (doubleSites M E z) I ∧ I ⊆ common z := by
    have finite : (doubleSites M E z).Finite := by
      apply ((drawn_info c.done.1).1.image (fun w => w.tip.rod.bar.level)).subset
      rintro t ⟨_, w, u, tw, eq, _⟩
      exact ⟨w, tw.1, eq⟩
    rcases (doubleSites M E z).eq_empty_or_nonempty with empty | nonempty
    · exact ⟨∅, ⟨empty.subset, Or.inl rfl⟩, Set.empty_subset _⟩
    obtain ⟨l, hl, low⟩ := Set.exists_min_image _ id finite nonempty
    obtain ⟨r, hr, high⟩ := Set.exists_max_image _ id finite nonempty
    refine ⟨Set.Icc l r, ⟨fun t ht => ⟨low t ht, high t ht⟩,
      Or.inr ⟨l, hl, r, hr, low r hr, rfl⟩⟩, ?_⟩
    exact ((port_connected hz.1).inter (port_connected hz.2.1)).out hl.1 hr.1
  have apart {z y : Entry × Entry} (hz : z ∈ opposite N U P) (hy : y ∈ opposite N U P)
      (rod : z.1.2 = y.1.2) (ne : z ≠ y) : Disjoint (common z) (common y) := by
    obtain ⟨hzL, hzR, rz, _, zpos, zneg, _⟩ := hz
    obtain ⟨hyL, hyR, ry, _, ypos, yneg, _⟩ := hy
    by_cases left : z.1 = y.1
    · have right : z.2 ≠ y.2 := fun right => ne (Prod.ext left right)
      have same : physical z.2 = physical y.2 :=
        Prod.ext (rz.symm.trans (rod.trans ry)) (zneg.trans yneg.symm)
      exact (entries_apart til _ _ hzR hyR same right).mono
        Set.inter_subset_right Set.inter_subset_right
    · have same : physical z.1 = physical y.1 := Prod.ext rod (zpos.trans ypos.symm)
      exact (entries_apart til _ _ hzL hyL same left).mono
        Set.inter_subset_left Set.inter_subset_left
  choose! H hH using pick
  exact ⟨H, hH, fun z hz y hy rod ne => (apart hz hy rod ne).mono (hH z hz).2 (hH y hy).2⟩

end Lax610153Proofs
