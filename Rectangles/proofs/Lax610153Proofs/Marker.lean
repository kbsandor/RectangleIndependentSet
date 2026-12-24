import Lax610153.Words

namespace Lax610153Proofs
open Lax610153.Words

variable {α : Type*} (σ : ℤ → α) (s : ℤ) (priority : ℤ → ℝ)

/-- The local part of the argument at distance at least 4s from stops.
A surviving central window forces a short period on the radius-2s word. -/
theorem surviving_period (hs : 0 < s)
    (survives : ∀ i ∈ Set.Icc (-s) s, ¬ Marked σ s priority i) :
    ∃ p : ℤ, 0 < p ∧ p ≤ s ∧ HasPeriod σ (2*s) p := by
  let I := Finset.Icc (-s) s
  have hn : I.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨i, hi, least⟩ := Finset.exists_min_image I priority hn
  obtain ⟨il, ir⟩ := Finset.mem_Icc.mp hi
  obtain ⟨a, edge, al, ar⟩ :
      ∃ a : ℤ, (i = a ∨ i = a + s) ∧ -s ≤ a ∧ a + s ≤ s := by
    by_cases h : i ≤ 0
    · exact ⟨i, Or.inl rfl, il, by omega⟩
    · exact ⟨i-s, Or.inr (by omega), by omega, by omega⟩
  by_contra no
  apply survives i ⟨il, ir⟩
  refine ⟨a, edge, ?_, ?_⟩
  · intro x hx y hy lt same
    obtain ⟨xl, xr⟩ := hx
    obtain ⟨yl, yr⟩ := hy
    refine no ⟨y - x, by omega, by omega, ?_⟩
    intro t tl tr
    have e := same (t-x) ⟨by omega, by omega⟩
    rwa [show x + (t-x) = t by omega, show y + (t-x) = t + (y-x) by omega] at e
  · rintro j ⟨jl, jr⟩
    exact least j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Near a central word each prospective forward window repeats a word,
so its distinctness test fails independently of the priorities. -/
theorem central_unmarked {p : ℤ} (hp : 0 < p) (hps : p ≤ s)
    (period : HasPeriod σ (10*s) p) :
    ∀ i ∈ Set.Icc (-s) s, ¬ Marked σ s priority i := by
  rintro i ⟨il, ir⟩ ⟨a, edge, distinct, _⟩
  apply distinct a ⟨le_rfl, by omega⟩ (a+p) ⟨by omega, by omega⟩ (by omega)
  rintro d ⟨dl, dr⟩
  rw [show a + p + d = a + d + p by omega]
  exact period (a + d) (by omega) (by omega)

end Lax610153Proofs
