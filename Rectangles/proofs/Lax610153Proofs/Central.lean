import Lax610153Proofs.Marker
import Lax610153Proofs.Periodic

/- Patching the short periodic words along a surviving itinerary.
Only symbols between -13s and 13s enter the deletion tests. -/

namespace Lax610153Proofs
open Lax610153.Words

variable {α : Type*} (σ : ℤ → α)

/-- Repeat the first period to extend an interval word to all integers. -/
theorem extend_period (a b p : ℤ) (hp : 0 < p)
    (period : ∀ t : ℤ, a ≤ t → t + p ≤ b → σ t = σ (t+p)) :
    ∃ f : ℤ → α, Function.Periodic f p ∧ ∀ t ∈ Set.Icc a b, f t = σ t := by
  let f := fun t => σ (a + (t-a) % p)
  have hf : Function.Periodic f p := by
    intro t
    unfold f
    rw [show t+p-a = t-a+p by omega, Int.add_emod_right]
  refine ⟨f, hf, ?_⟩
  have aux (k : ℕ) : ∀ t ∈ Set.Icc a b, t < a + (k : ℤ) → f t = σ t := by
    induction k with
    | zero => rintro t ⟨tl, tr⟩ h; omega
    | succ k ih =>
      rintro t ⟨tl, tr⟩ h
      by_cases small : t < a + p
      · unfold f
        rw [Int.emod_eq_of_lt (by omega) (by omega), show a+(t-a) = t by omega]
      · have he := period (t-p) (by omega) (by omega)
        have hshift := hf (t-p)
        rw [sub_add_cancel] at he hshift
        exact hshift.trans ((ih (t-p) ⟨by omega, by omega⟩ (by omega)).trans he)
  rintro t ⟨tl, tr⟩
  exact aux ((t-a).toNat+1) t ⟨tl, tr⟩ (by omega)

private theorem translate_mark {s u i : ℤ} {priority : ℤ → ℝ}
    (m : Marked (fun t => σ (u+t)) s (fun t => priority (u+t)) i) :
    Marked σ s priority (u+i) := by
  obtain ⟨a, edge, distinct, least⟩ := m
  refine ⟨u+a, by omega, ?_, ?_⟩
  · rintro x ⟨xl, xr⟩ y ⟨yl, yr⟩ lt same
    apply distinct (x-u) ⟨by omega, by omega⟩ (y-u) ⟨by omega, by omega⟩ (by omega)
    intro d hd
    change σ (u+(x-u+d)) = σ (u+(y-u+d))
    rw [show u+(x-u+d) = x+d by omega, show u+(y-u+d) = y+d by omega]
    exact same d hd
  · rintro j ⟨jl, jr⟩
    have e := least (j-u) ⟨by omega, by omega⟩
    simpa only [add_sub_cancel] using e

/-- The centrality conclusion in Section 2.2. The hypothesis on markings
uses only complete windows, as holds deep inside a surviving walk. -/
theorem central_period (s : ℤ) (priority : ℤ → ℝ) (hs : 0 < s)
    (survives : ∀ i ∈ Set.Icc (-(9*s)) (9*s), ¬ Marked σ s priority i) :
    ∃ p : ℤ, 0 < p ∧ p ≤ s ∧ HasPeriod σ (10*s) p := by
  let agreesAround := fun (f : ℤ → α) (u : ℤ) => ∀ t ∈ Set.Icc (u-2*s) (u+2*s), f t = σ t
  have localWord (u : ℤ) (hu : u ∈ Set.Icc (-(8*s)) (8*s)) :
      ∃ (p : ℤ) (f : ℤ → α), 0 < p ∧ p ≤ s ∧ Function.Periodic f p ∧ agreesAround f u := by
    obtain ⟨ul, ur⟩ := hu
    have hn : ∀ i ∈ Set.Icc (-s) s,
        ¬ Marked (fun t => σ (u+t)) s (fun t => priority (u+t)) i := by
      rintro i ⟨il, ir⟩ m
      exact survives (u+i) ⟨by omega, by omega⟩ (translate_mark σ m)
    obtain ⟨p, hp, hps, short⟩ := surviving_period _ s _ hs hn
    have period : ∀ t, u - 2*s ≤ t → t+p ≤ u + 2*s → σ t = σ (t+p) := by
      intro t tl tr
      have e := short (t-u) (by omega) (by omega)
      change σ (u+(t-u)) = σ (u+(t-u+p)) at e
      rwa [show u+(t-u) = t by omega, show u+(t-u+p) = t+p by omega] at e
    obtain ⟨f, hf, hm⟩ := extend_period σ _ _ _ hp period
    exact ⟨p, f, hp, hps, hf, hm⟩
  obtain ⟨p, f, hp, hps, hf, center⟩ := localWord 0 ⟨by omega, by omega⟩
  have step (u v : ℤ) (hv : v ∈ Set.Icc (-(8*s)) (8*s))
      (near : u-1 ≤ v ∧ v ≤ u+1) (hu : agreesAround f u) : agreesAround f v := by
    obtain ⟨q, g, hq, hqs, hg, mg⟩ := localWord v hv
    have e : f = g := by
      apply periodic_unique f g p q s hp hq hps hqs hf hg (u-s)
      rintro i ⟨il, ir⟩
      exact (hu i ⟨by omega, by omega⟩).trans (mg i ⟨by omega, by omega⟩).symm
    exact e.symm ▸ mg
  have reach (k : ℕ) : ∀ u ∈ Set.Icc (-(8*s)) (8*s),
      -(k : ℤ) ≤ u → u ≤ k → agreesAround f u := by
    induction k with
    | zero =>
      intro u _ l r
      rwa [show u = 0 by omega]
    | succ k ih =>
      rintro u ⟨ul, ur⟩ l r
      rcases lt_trichotomy u 0 with neg | eq | pos
      · exact step (u+1) u ⟨ul,ur⟩ (by omega) (ih _ ⟨by omega, by omega⟩ (by omega) (by omega))
      · exact eq.symm ▸ center
      · exact step (u-1) u ⟨ul,ur⟩ (by omega) (ih _ ⟨by omega, by omega⟩ (by omega) (by omega))
  have whole (t : ℤ) (l : -(10*s) ≤ t) (r : t ≤ 10*s) : f t = σ t := by
    let u := max (-(8*s)) (min t (8*s))
    exact reach (8*s).toNat u ⟨by omega, by omega⟩ (by omega) (by omega)
      t ⟨by omega, by omega⟩
  refine ⟨p, hp, hps, ?_⟩
  intro t tl tr
  rw [← whole t tl (by omega), ← whole (t+p) (by omega) tr, hf t]

end Lax610153Proofs
