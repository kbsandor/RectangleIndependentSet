import Lax610153.CellGrid

/-!
# Constancy on sites attached to a linked target block
-/

namespace Lax610153Proofs

open Lax610153.CellGrid
open scoped Classical

/-- Agreement on adjacent selected sites propagates along the descending
predecessor chain and across the linked target block. -/
theorem site_constancy {α : Type} (W : Finset Site) (tag : Site → α) (target : α)
    (S : Site → Prop) (prev : Site → Site) (ht : Site → ℕ)
    (block : linked (W.filter (fun p => tag p = target)))
    (full : ∀ p ∈ W, tag p = target → S p)
    (step : ∀ p ∈ W, S p → tag p ≠ target →
      prev p ∈ W ∧ S (prev p) ∧ ht (prev p) < ht p ∧ neighbor p (prev p))
    (c : Site → Prop)
    (eq : ∀ p ∈ W, S p → ∀ q ∈ W, S q → neighbor p q → (c p ↔ c q)) :
    ∀ p ∈ W, S p → ∀ q ∈ W, S q → (c p ↔ c q) := by
  let targetSites := W.filter (fun p => tag p = target)
  have target_selected {p : Site} (hp : p ∈ targetSites) : p ∈ W ∧ S p := by
    obtain ⟨inW, same⟩ := Finset.mem_filter.mp hp
    exact ⟨inW, full p inW same⟩
  have block_agrees (p : Site) (hp : p ∈ targetSites) (q : Site) (hq : q ∈ targetSites) :
      c p ↔ c q := by
    let agreeing := targetSites.filter (fun x => c p ↔ c x)
    have all : agreeing = targetSites := by
      by_contra missing
      have nonempty : agreeing.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, Iff.rfl⟩⟩
      obtain ⟨x, hx, y, hy, no, adj⟩ :=
        block agreeing (Finset.filter_subset _ _) nonempty missing
      obtain ⟨hx', same⟩ := Finset.mem_filter.mp hx
      have left := target_selected hx'
      have right := target_selected hy
      exact no (Finset.mem_filter.mpr ⟨hy, same.trans (eq x left.1 left.2 y right.1 right.2 adj)⟩)
    exact (Finset.mem_filter.mp (all.symm ▸ hq : q ∈ agreeing)).2
  have reaches (p : Site) (hp : p ∈ W) (active : S p) : ∃ q ∈ targetSites, c p ↔ c q := by
    induction p using (measure ht).wf.induction with
    | h p ih =>
      by_cases here : tag p = target
      · exact ⟨p, Finset.mem_filter.mpr ⟨hp, here⟩, Iff.rfl⟩
      · obtain ⟨there, active', decrease, adj⟩ := step p hp active here
        obtain ⟨q, hq, same⟩ := ih (prev p) decrease there active'
        exact ⟨q, hq, (eq p hp active (prev p) there active' adj).trans same⟩
  intro p hp sp q hq sq
  obtain ⟨r, hr, pr⟩ := reaches p hp sp
  obtain ⟨t, ht, qt⟩ := reaches q hq sq
  exact pr.trans ((block_agrees r hr t ht).trans qt.symm)

end Lax610153Proofs
