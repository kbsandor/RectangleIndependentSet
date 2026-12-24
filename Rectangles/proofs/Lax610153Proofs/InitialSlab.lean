import Lax610153.Overlay
import Lax610153Proofs.SlabLevel

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.Spines Lax610153.Levels Lax610153.StripSchedule
open Lax610153.Strips Lax610153.RowAccounting Lax610153.WholeStrips
open Lax610153.SweepCharges Lax610153.Slabs Lax610153.Overlay
open Lax610153.Versions (Record base)

/-- The initial version, with its one path row and no cycles, has one
whole strip. That strip covers the frame, even if there are no cuts. -/
theorem initial_frame_strip {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s}
    {X : Sheet m s} {v : Fin m} (hs : 0 < s) (h : presents r X)
    (single : (X.layers v).rings = ∅ ∧ (locations (X.paths v)).ncard = 1) :
    ∃ i : Index s, members X v = {i} ∧ zone A i = boxSet B := by
  classical
  let W := (members_finite h v).toFinset
  have noSlots : slots (X.layers v) = ∅ := by
    ext p
    simp [slots, single.1]
  have count : ∑ i ∈ W, rows i = 1 := by
    rw [row_sum hs h v, noSlots, single.2, Set.ncard_empty, Nat.add_zero]
  have card : W.card ≤ 1 := by
    rw [← count]
    simpa only [Finset.sum_const, smul_eq_mul, Nat.mul_one] using
      (Finset.sum_le_sum (s := W) (f := fun _ => 1) (g := rows)
        (fun i hi => (row_data h ((members_finite h v).mem_toFinset.mp hi)).1))
  have positive : 0 < W.card := by
    apply Finset.card_pos.mpr
    by_contra! empty
    simp [empty] at count
  obtain ⟨i, one⟩ := Finset.card_eq_one.mp (show W.card = 1 by omega)
  have membersEq : members X v = {i} := by
    ext j
    rw [← (members_finite h v).mem_toFinset, show (members_finite h v).toFinset = W from rfl, one]
    simp
  refine ⟨i, membersEq, ?_⟩
  have cover := (whole_partition h v).1
  simpa [membersEq] using cover

/-- Initially every free segment already lies in the interior of the
whole strip. Only the selected cuts incur a contact charge. -/
theorem initial_slab_loss {ι : Type} {S : ι → Segment} {B : Cell} {m s : ℕ}
    {k l : Level S B m s} {X Y : Sheet m s} {v : Fin m} {D : Stage ι s}
    {H : Memory} {F : Finset Segment} {G d : ℕ}
    (hs : 0 < s) (h : presents k.book X)
    (single : (X.layers v).rings = ∅ ∧ (locations (X.paths v)).ncard = 1)
    (here : AtScale F v G d H k l X Y D) (price : limits S k.q.free k.A d) :
    ∃ R : Finset ι, R.card ≤ 168*(d+2)*((s+1)*(base s)^m) * selected D ∧
      ∀ a ∈ k.q.free, a ∉ R → ∃ i ∈ D.strips, ∃ P ∈ D.slabs i, points (S a) ⊆ interior P := by
  classical
  obtain ⟨i, member, frame⟩ := initial_frame_strip hs h single
  have hi : i ∈ members X v := by simp [member]
  have Dstrip : D.strips = {i} := by
    apply Finset.coe_injective
    rw [here.index, member, Finset.coe_singleton]
  let cost := 168*(d+2)*((s+1)*(base s)^m)
  have each (t : ℝ) (_ht : t ∈ D.cuts i) :
      ∃ R : Finset ι, R.card ≤ cost ∧ ∀ a ∉ R, a ∈ k.q.free →
        respects (S a) (portion k.A i t) :=
    free_sides k.book price (prefix_state h hi t) ((strip_intervals hs h hi).2 t)
  obtain ⟨R, size, safe⟩ := collect_fixed (D.cuts i) cost
    (fun t a => a ∈ k.q.free → respects (S a) (portion k.A i t)) each
  obtain ⟨_, _, _, division⟩ := here.chosen
  refine ⟨R, ?_, ?_⟩
  · simpa only [selected, cutCount, Dstrip, Finset.sum_singleton, Nat.mul_comm, cost] using size
  · intro a ha away
    have inside : points (S a) ⊆ interior (zone k.A i) := by
      rw [frame, boxSet, interior_prod_eq, interior_Icc, interior_Icc]
      exact k.recorded.valid.input.inside a ha
    obtain ⟨P, ⟨hP, sub⟩, _⟩ := division.located i hi (S a)
      ⟨inside, fun t ht => safe a away t ht ha⟩
    exact ⟨i, Dstrip ▸ Finset.mem_singleton_self i, P, hP, sub⟩

end Lax610153Proofs
