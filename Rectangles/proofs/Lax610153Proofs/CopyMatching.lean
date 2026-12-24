import Lax610153.Copies
import Lax610153Proofs.ClockLaws

namespace Lax610153Proofs
open Lax610153.Transfer Lax610153.Copies Lax610153.Schedules Lax610153.Groups

theorem match_by_key {α : Type} (key : Entry → α) {Z : Set (Entry × Entry)} {H : Entry × Entry → Set ℝ}
    {old new : Entry → ℝ → ℝ} (keys : ∀ z ∈ Z, key z.1 = key z.2)
    (dis : ∀ z ∈ Z, ∀ w ∈ Z, key z.1 = key w.1 → z ≠ w → Disjoint (H z) (H w))
    (clocks : ∀ z ∈ Z, Clock (old z.1) ∧ Clock (new z.2)) :
    PartialMatching (graphOf Z H old new) := by
  constructor
  · rintro x y z ⟨xy, t, ht, oldt, newt⟩ ⟨xz, u, hu, oldu, newu⟩
    have tu : t = u := (clocks _ xy).1.bij.1 (oldt.trans oldu.symm)
    subst u
    have same : (x.1, y.1) = (x.1, z.1) := by
      by_contra ne
      exact Set.disjoint_left.mp (dis _ xy _ xz rfl ne) ht hu
    have entry : y.1 = z.1 := congrArg (fun p : Entry × Entry => p.2) same
    exact Prod.ext entry (newt.symm.trans (entry.symm ▸ newu))
  · rintro x y z ⟨yx, t, ht, oldt, newt⟩ ⟨zx, u, hu, oldu, newu⟩
    have tu : t = u := (clocks _ yx).2.bij.1 (newt.trans newu.symm)
    subst u
    have key : key y.1 = key z.1 := (keys _ yx).trans (keys _ zx).symm
    have same : (y.1, x.1) = (z.1, x.1) := by
      by_contra ne
      exact Set.disjoint_left.mp (dis _ yx _ zx key ne) ht hu
    have entry : y.1 = z.1 := congrArg (fun p : Entry × Entry => p.1) same
    exact Prod.ext entry (oldt.symm.trans (entry.symm ▸ oldu))

/-- Reading the physical overlap in the two port clocks gives a partial matching. -/
theorem copy_matching {Z : Set (Entry × Entry)} {H : Entry × Entry → Set ℝ}
    {old new : Entry → ℝ → ℝ} (keys : ∀ z ∈ Z, physical z.1 = physical z.2)
    (dis : ∀ z ∈ Z, ∀ w ∈ Z, physical z.1 = physical w.1 → z ≠ w → Disjoint (H z) (H w))
    (clocks : ∀ z ∈ Z, Clock (old z.1) ∧ Clock (new z.2)) :
    PartialMatching (graphOf Z H old new) := by
  exact match_by_key physical keys dis clocks

/-- Distinct destination ports in a panel agree on source panel and time
when both transfers preserve their clocks. -/
theorem common_time {Z : Set (Entry × Entry)} {H : Entry × Entry → Set ℝ}
    {old new : Entry → ℝ → ℝ}
    (source : ∀ z ∈ Z, ∀ w ∈ Z, z.2.1 = w.2.1 → z.1.1 = w.1.1)
    (same : ∀ z ∈ Z, ∀ w ∈ Z, z.2.1 = w.2.1 → z.2 ≠ w.2 →
      (∀ t ∈ H z, old z.1 t = new z.2 t))
    (matched : PartialMatching (graphOf Z H old new)) : Coherent (graphOf Z H old new) := by
  intro x y z w xy zw coincide
  have panel : y.1.1 = w.1.1 := congrArg (fun p : Set Cell × ℝ => p.1) coincide
  have time : y.2 = w.2 := congrArg (fun p : Set Cell × ℝ => p.2) coincide
  by_cases entry : y.1 = w.1
  · have eq : y = w := Prod.ext entry time
    subst w
    exact congrArg position (matched.2 y x z xy zw)
  · obtain ⟨a, t, ht, oldt, newt⟩ := xy
    obtain ⟨b, u, hu, oldu, newu⟩ := zw
    have original := source _ a _ b panel
    have xTime := oldt.symm.trans ((same _ a _ b panel entry t ht).trans newt)
    have zTime := oldu.symm.trans ((same _ b _ a panel.symm (Ne.symm entry) u hu).trans newu)
    exact Prod.ext original (xTime.trans (time.trans zTime.symm))

end Lax610153Proofs
