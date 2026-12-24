import Lax610153Proofs.AnchorStep
import Lax610153Proofs.GroupCutAnchors
import Lax610153Proofs.TrimBand

namespace Lax610153Proofs
open Lax610153.Bands Lax610153.TimeRanges Lax610153.CyclicStrip Lax610153.PrefixOrder

variable {s : ℕ} {C : Cycle s}

/-- A real rank cutoff uses at most one interval for preceding clusters
and one per offset of the current cluster on each row. The cutoff can
also fall between attained ranks. -/
theorem prefix_rank_rows (reg : Regular C) (z : ℝ) :
    ∃ W : Set (Set Tick), W.Finite ∧ W.ncard ≤ (s + 1) * C.len ∧
      (∀ I ∈ W, Band I) ∧ (∀ a, occupies C (part C {x | anchor C x ≤ z}) a ↔
        ∃ I ∈ W, ∃ x ∈ I, x.1 = a.1) := by
  let window : Option (Fin s) → Set ℝ
    | none => {x | x < z ∧ x ∉ cluster C z}
    | some j => {x ∈ cluster C z | offset C x = j.val ∧ anchor C x ≤ z}
  let zone (j : Option (Fin s)) := window j ∩ time '' C.base
  let keys : Set (Option (Fin s) × Fin C.len) := {p | (zone p.1).Nonempty}
  let row (p : Option (Fin s) × Fin C.len) := C.row p.2 '' part C (zone p.1)
  have windowOrder : ∀ j, (window j).OrdConnected
    | none => preceding_interval reg z
    | some j => anchor_fiber_at reg z z j
  have zoneOrder (j : Option (Fin s)) : (zone j).OrdConnected :=
    (windowOrder j).inter (time_band reg.band)
  have incl (j) : window j ⊆ {x | anchor C x ≤ z} := by
    rw [anchor_sublevel reg z]
    cases j with
    | none => exact fun _ h => Or.inl h
    | some _ => exact fun _ h => Or.inr ⟨h.1, h.2.2⟩
  have cover {x : ℝ} (hx : x ∈ {x | anchor C x ≤ z}) : ∃ j, x ∈ window j := by
    rw [anchor_sublevel reg z] at hx
    rcases hx with before | ⟨member, below⟩
    · exact ⟨none, before⟩
    · have positive : (0 : ℤ) < s := Int.natCast_pos.mpr (Nat.zero_lt_of_lt C.shift.isLt)
      have upper := Int.emod_lt_of_pos (C.num x - (C.shift.val : ℤ)) positive
      have bound : offset C x < s := by unfold offset; omega
      exact ⟨some ⟨offset C x, bound⟩, member, rfl, below⟩
  have finite : keys.Finite := Set.toFinite _
  refine ⟨row '' keys, finite.image _, ?_, ?_, ?_⟩
  · calc
      (row '' keys).ncard ≤ keys.ncard := Set.ncard_image_le finite
      _ ≤ (Set.univ : Set (Option (Fin s) × Fin C.len)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = _ := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
          Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
  · rintro _ ⟨p, hp, rfl⟩
    exact trimmed_row reg.band _ (zoneOrder p.1) Set.inter_subset_right hp (reg.maps p.2 p.2.isLt)
  · intro a
    constructor
    · rintro ⟨x, hx, i, hi, same⟩
      obtain ⟨j, hj⟩ := cover hx.2
      have zx : time x ∈ zone j := ⟨hj, Set.mem_image_of_mem time hx.1⟩
      let p : Option (Fin s) × Fin C.len := (j, ⟨i, hi⟩)
      have key : p ∈ keys := ⟨time x, zx⟩
      exact ⟨row p, Set.mem_image_of_mem row key, C.row i x, ⟨x, ⟨hx.1, zx⟩, rfl⟩, same⟩
    · rintro ⟨_, ⟨p, _, rfl⟩, _, ⟨x, hx, rfl⟩, same⟩
      exact ⟨x, ⟨hx.1, incl p.1 hx.2.1⟩, p.2, p.2.isLt, same⟩

/-- The old time-indexed prefix is the real rank cutoff at the anchor
of the queried time. -/
theorem prefix_rows (reg : Regular C) (z : ℝ) :
    ∃ W : Set (Set Tick), W.Finite ∧ W.ncard ≤ (s + 1) * C.len ∧
      (∀ I ∈ W, Band I) ∧ (∀ a, reading C z a ↔ ∃ I ∈ W, ∃ x ∈ I, x.1 = a.1) := by
  have eq : upto C z = {x | anchor C x ≤ anchor C z} :=
    Set.ext fun _ => upto_iff_anchor_le reg
  simpa only [reading, eq] using prefix_rank_rows reg (anchor C z)

end Lax610153Proofs
