import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact

namespace Lax610153Proofs

/-- The gap around `x` in a closed set has nearest contacts on both sides, provided there
are contacts at `l` and `r`. -/
theorem wall_gap {T : Set ℝ} (ht : IsClosed T) {l x r : ℝ} (hx : x ∈ Set.Ioo l r)
    (hl : l ∈ T) (hr : r ∈ T) (hp : x ∉ T) :
    ∃ a b : ℝ, l ≤ a ∧ a < x ∧ x < b ∧ b ≤ r ∧ a ∈ T ∧ b ∈ T ∧
      ∀ y ∈ Set.Ioo a b, y ∉ T := by
  have leftCompact : IsCompact (Set.Icc l x ∩ T) := isCompact_Icc.inter_right ht
  have rightCompact : IsCompact (Set.Icc x r ∩ T) := isCompact_Icc.inter_right ht
  obtain ⟨a, ha⟩ := leftCompact.exists_isGreatest ⟨l, ⟨le_rfl, hx.1.le⟩, hl⟩
  obtain ⟨b, hb⟩ := rightCompact.exists_isLeast ⟨r, ⟨hx.2.le, le_rfl⟩, hr⟩
  obtain ⟨⟨hla, hax⟩, haT⟩ := ha.1
  obtain ⟨⟨hxb, hbr⟩, hbT⟩ := hb.1
  have ha_lt : a < x := hax.lt_of_ne (fun e => hp (e ▸ haT))
  have hb_lt : x < b := hxb.lt_of_ne (fun e => hp (e.symm ▸ hbT))
  refine ⟨a, b, hla, ha_lt, hb_lt, hbr, haT, hbT, ?_⟩
  intro y hy hyT
  rcases le_total y x with hyx | hxy
  · exact hy.1.not_ge (ha.2 ⟨⟨hla.trans hy.1.le, hyx⟩, hyT⟩)
  · exact hy.2.not_ge (hb.2 ⟨⟨hxy, hy.2.le.trans hbr⟩, hyT⟩)

/-- A closed contact set that omits the origin and contains `r > 0` has a first contact
in the positive direction, at distance at most `r`. -/
theorem first_contact {T : Set ℝ} (ht : IsClosed T) (h0 : (0 : ℝ) ∉ T)
    {r : ℝ} (hr : 0 < r) (h : r ∈ T) :
    ∃ t ∈ Set.Ioc (0 : ℝ) r, t ∈ T ∧ ∀ u ∈ Set.Ico (0 : ℝ) t, u ∉ T := by
  have compact : IsCompact (Set.Icc (0 : ℝ) r ∩ T) := isCompact_Icc.inter_right ht
  obtain ⟨t, ht_min⟩ := compact.exists_isLeast ⟨r, ⟨hr.le, le_rfl⟩, h⟩
  obtain ⟨⟨h0t, htr⟩, htT⟩ := ht_min.1
  have ht_pos : 0 < t := h0t.lt_of_ne (fun e => h0 (e.symm ▸ htT))
  refine ⟨t, ⟨ht_pos, htr⟩, htT, ?_⟩
  intro u hu huT
  exact hu.2.not_ge (ht_min.2 ⟨⟨hu.1, hu.2.le.trans htr⟩, huT⟩)

end Lax610153Proofs
