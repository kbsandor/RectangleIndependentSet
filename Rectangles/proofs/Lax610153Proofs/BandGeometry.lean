import Lax610153.Shapes

namespace Lax610153Proofs
open Lax610153.Shapes Lax610153.Definitions

/-- A band can be split at any coordinatewise intermediate contact. -/
theorem band_union {p q r : Point} (hp : p ≤ q) (hq : q ≤ r) :
    band p q ∪ band q r = band p r := by
  ext z
  change p.1 ≤ q.1 ∧ p.2 ≤ q.2 at hp
  change q.1 ≤ r.1 ∧ q.2 ≤ r.2 at hq
  simp only [band, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨x0, y0, xq, yq, grow⟩ | ⟨x0, y0, xr, yr, grow⟩)
    · refine ⟨x0, y0, xq.trans hq.1, yq.trans hq.2, ?_⟩
      rcases grow with ⟨lt, px⟩ | ⟨lt, py⟩
      · exact Or.inl ⟨lt.trans_le hq.1, px⟩
      · exact Or.inr ⟨lt.trans_le hq.2, py⟩
    · refine ⟨x0, y0, xr, yr, ?_⟩
      rcases grow with ⟨lt, qx⟩ | ⟨lt, qy⟩
      · exact Or.inl ⟨hp.1.trans_lt lt, hp.1.trans qx⟩
      · exact Or.inr ⟨hp.2.trans_lt lt, hp.2.trans qy⟩
  · rintro ⟨x0, y0, xr, yr, grow⟩
    by_cases xq : z.1 ≤ q.1
    · by_cases yq : z.2 ≤ q.2
      · rcases grow with ⟨lt, px⟩ | ⟨lt, py⟩
        · rcases lt_or_eq_of_le hp.1 with less | equal
          · exact Or.inl ⟨x0, y0, xq, yq, Or.inl ⟨less, px⟩⟩
          · exact Or.inr ⟨x0, y0, xr, yr, Or.inl ⟨equal ▸ lt, equal ▸ px⟩⟩
        · rcases lt_or_eq_of_le hp.2 with less | equal
          · exact Or.inl ⟨x0, y0, xq, yq, Or.inr ⟨less, py⟩⟩
          · exact Or.inr ⟨x0, y0, xr, yr, Or.inr ⟨equal ▸ lt, equal ▸ py⟩⟩
      · have lt := lt_of_not_ge yq
        exact Or.inr ⟨x0, y0, xr, yr, Or.inr ⟨lt.trans_le yr, lt.le⟩⟩
    · have lt := lt_of_not_ge xq
      exact Or.inr ⟨x0, y0, xr, yr, Or.inl ⟨lt.trans_le xr, lt.le⟩⟩

private theorem closure_halfOpen (a b : ℝ) :
    closure (Set.Ioc a b) = {x | a < b ∧ x ∈ Set.Icc a b} := by
  by_cases h : a < b
  · rw [closure_Ioc h.ne]
    ext x
    simp [h]
  · rw [Set.Ioc_eq_empty h, closure_empty]
    simp [h]

/-- The band is the closure of the extra part of the larger anchored box.
A strip of zero width contributes the empty set before taking closure. -/
theorem band_regular {p q : Point} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) (_le : p ≤ q)
    (_pos : 0 < q.1 ∧ 0 < q.2) : band p q = closure (anchored q \ anchored p) := by
  have diff : anchored q \ anchored p =
      Set.Ioc p.1 q.1 ×ˢ Set.Icc 0 q.2 ∪ Set.Icc 0 q.1 ×ˢ Set.Ioc p.2 q.2 := by
    ext z
    simp only [anchored, Set.mem_sdiff, Set.mem_union, Set.mem_prod, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨x0, xr⟩, ⟨y0, yr⟩⟩, outer⟩
      by_cases px : z.1 ≤ p.1
      · exact Or.inr ⟨⟨x0, xr⟩,
          ⟨lt_of_not_ge (fun py => outer ⟨⟨x0, px⟩, ⟨y0, py⟩⟩), yr⟩⟩
      · exact Or.inl ⟨⟨lt_of_not_ge px, xr⟩, ⟨y0, yr⟩⟩
    · rintro (⟨⟨px, xr⟩, y⟩ | ⟨x, ⟨py, yr⟩⟩)
      · exact ⟨⟨⟨hp.1.trans px.le, xr⟩, y⟩, fun h => px.not_ge h.1.2⟩
      · exact ⟨⟨x, ⟨hp.2.trans py.le, yr⟩⟩, fun h => py.not_ge h.2.2⟩
  rw [diff, closure_union, closure_prod_eq, closure_prod_eq, closure_halfOpen, closure_halfOpen,
    closure_Icc, closure_Icc]
  ext z
  simp only [band, Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨x0, y0, xr, yr, ⟨lt, px⟩ | ⟨lt, py⟩⟩
    · exact Or.inl ⟨⟨lt, ⟨px, xr⟩⟩, ⟨y0, yr⟩⟩
    · exact Or.inr ⟨⟨x0, xr⟩, ⟨lt, ⟨py, yr⟩⟩⟩
  · rintro (⟨⟨lt, ⟨px, xr⟩⟩, ⟨y0, yr⟩⟩ | ⟨⟨x0, xr⟩, ⟨lt, ⟨py, yr⟩⟩⟩)
    · exact ⟨hp.1.trans px, y0, xr, yr, Or.inl ⟨lt, px⟩⟩
    · exact ⟨x0, hp.2.trans py, xr, yr, Or.inr ⟨lt, py⟩⟩

end Lax610153Proofs
