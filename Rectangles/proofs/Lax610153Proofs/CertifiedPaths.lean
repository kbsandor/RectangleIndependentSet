import Lax610153Proofs.RestoreTiling
import Lax610153Proofs.FamilyCaps
import Lax610153Proofs.StripExhaustion
import Lax610153Proofs.NoReverseSymbol

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor
open Lax610153.Versions (Record base)
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Paths
open Lax610153.Bands Lax610153.Strips Lax610153.CyclicStrip Lax610153.StripFamily

/-- A positive certified walk is exactly a subwalk of one of the two
directions of a restored path, or a journey on one ring within its bound. -/
theorem certified_paths {B : Cell} {A : Source B} {m s z : ℕ} {r : Record A m s}
    {M : Fin m → Layer s} (hs : 0 < s) (h : Lax610153.StripFamily.valid r M z) (v : Fin m) :
    let k := (base s)^m
    let N := M v
    ∃ V, Tiling {x ∈ states r | ¬onRing N.rings x} N.path V ∧
      (∀ u ∈ V, u.len ≤ k) ∧
      (locations V).ncard ≤ (k+1)^2 * (24 * (z + 2 * (z * k) + 2 * r.D.ncard) + 12 * A.U.ncard) ∧
      ∀ x n, 0 < n → (certified N x n ↔
        (∃ u ∈ V, ∃ t ∈ u.start, ∃ i, i+n ≤ u.len ∧
          (x = u.route t i ∨ x = flipPath u.len (u.route t) i)) ∨
        (∃ C ∈ N.rings, n ≤ s*C.len ∧ ∃ y, journey (edges C C.base) n x y)) := by
  intro k N
  have ready := h.1 v
  obtain ⟨_, cap, shortPaths⟩ := family_caps hs h v
  obtain ⟨V, tiling, lengths, count⟩ := restore_tiling r ready cap shortPaths
  refine ⟨V, tiling, lengths, count, ?_⟩
  have flips (x : Tick) (hx : x ∈ {x ∈ states r | ¬onRing N.rings x}) :
      other x ∈ {x ∈ states r | ¬onRing N.rings x} :=
    ⟨hx.1, hx.2⟩
  intro x n pos
  constructor
  · rintro ⟨a, start, path | ⟨C, hC, cn, run⟩⟩
    · have first := path 0 pos
      have inside : a 0 ∈ {x ∈ states r | ¬onRing N.rings x} :=
        ⟨pair_inside r _ _ (ready.sub _ _ first), ready.away _ _ first⟩
      obtain ⟨u, hu, t, ht, i, within, traces⟩ :=
        strip_exhaustion ready.paired tiling flips inside path
      refine Or.inl ⟨u, hu, t, ht, i, within, ?_⟩
      rcases traces with fwd | rev
      · exact Or.inl (start.symm.trans (by simpa only [Nat.add_zero] using fwd 0 (Nat.zero_le n)))
      · exact Or.inr (start.symm.trans (by simpa only [Nat.add_zero] using rev 0 (Nat.zero_le n)))
    · exact Or.inr ⟨C, hC, cn, a n, start ▸ follows_journey run⟩
  · rintro (⟨u, hu, t, ht, i, within, start⟩ | ⟨C, hC, cn, y, run⟩)
    · have suffix {a : ℕ → Tick} (go : follows N.path u.len a) (start : x = a i) :
          certified N x n := by
        refine ⟨fun j => a (i+j), ?_, Or.inl ?_⟩
        · simpa only [Nat.add_zero] using start.symm
        · intro j hj
          have edge := go (i+j) (by omega)
          simpa only [Nat.add_assoc] using edge
      have trace := (tiling.valid u hu).trace t ht
      exact start.elim (suffix trace.1) (suffix (reverse_complete ready.paired trace).1)
    · obtain ⟨a, trace, start, _⟩ := journey_run run
      exact ⟨a, start, Or.inr ⟨C, hC, cn, trace⟩⟩

end Lax610153Proofs
