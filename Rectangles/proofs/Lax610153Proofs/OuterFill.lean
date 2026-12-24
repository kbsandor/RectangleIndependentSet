import Lax610153Proofs.NetCells

namespace Lax610153Proofs

open Lax610153.CellGrid Lax610153.GridIndex Lax610153.PlaneNet

private theorem rim_nonempty {A : Finset Site} (nonempty : A.Nonempty) :
    (support (edge A)).Nonempty := by
  obtain ⟨p, hp, lowest⟩ := Finset.exists_min_image A Prod.snd nonempty
  have below : south p ∉ A := by
    intro hit
    have bound : p.2 ≤ p.2 - 1 := lowest (south p) hit
    omega
  exact ⟨p, east p, (rim_east A p).mpr fun iffMem => below (iffMem.mp hp)⟩

private theorem compare_toggles {a b c d : Prop}
    (below : b ↔ d) (changes : (a ↔ b) ↔ (c ↔ d)) : a ↔ c := by
  tauto

/-- The boundary of a finite cell set determines membership by
propagation from below. -/
private theorem cells_of_boundary {A B : Finset Site} (same : edge A = edge B) : A = B := by
  classical
  let bad := (A ∪ B).filter fun p => ¬ (p ∈ A ↔ p ∈ B)
  have bad_iff (p : Site) : p ∈ bad ↔ ¬ (p ∈ A ↔ p ∈ B) := by
    simp only [bad, Finset.mem_filter, Finset.mem_union]
    tauto
  ext p
  by_contra differs
  obtain ⟨q, hq, lowest⟩ := Finset.exists_min_image bad Prod.snd ⟨p, (bad_iff p).mpr differs⟩
  have below : south q ∈ A ↔ south q ∈ B := by
    by_contra other
    have bound : q.2 ≤ q.2 - 1 := lowest (south q) ((bad_iff _).mpr other)
    omega
  have sameChange : (¬ (q ∈ A ↔ south q ∈ A)) ↔ ¬ (q ∈ B ↔ south q ∈ B) := by
    rw [← rim_east A q, ← rim_east B q, same]
  have sameParity : (q ∈ A ↔ south q ∈ A) ↔ (q ∈ B ↔ south q ∈ B) := by
    simpa only [Classical.not_not] using sameChange.not
  exact (bad_iff q).mp hq (compare_toggles below sameParity)

private theorem pair_covers {u v a b y : Site} (different : u ≠ v)
    (hu : u = a ∨ u = b) (hv : v = a ∨ v = b) (hy : y = a ∨ y = b) :
    y = u ∨ y = v := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact (different (hu.trans hv.symm)).elim
  · exact hy.imp (fun eq => eq.trans hu.symm) (fun eq => eq.trans hv.symm)
  · exact hy.elim (fun eq => Or.inr (eq.trans hv.symm)) (fun eq => Or.inl (eq.trans hu.symm))
  · exact (different (hu.trans hv.symm)).elim

/-- A nonempty finite-cell boundary contained in a cycle exhausts that cycle. -/
private theorem cycle_subboundary {A W : Finset Site} (cy : cycle (edge W))
    (sub : ∀ x y, edge A x y → edge W x y) (nonempty : (support (edge A)).Nonempty) :
    edge A = edge W := by
  have support_sub {x : Site} (hx : x ∈ support (edge A)) : x ∈ support (edge W) := by
    obtain ⟨y, hit⟩ := hx
    exact ⟨y, sub x y hit⟩
  have at_vertex {x : Site} (hx : x ∈ support (edge A)) (y : Site) (hit : edge W x y) :
      edge A x y := by
    obtain ⟨u, v, different, eu, ev⟩ := grid_two A x hx
    obtain ⟨a, b, _, only⟩ := cy.2.2.2 x (support_sub hx)
    rcases pair_covers different ((only u).mp (sub x u eu)) ((only v).mp (sub x v ev))
      ((only y).mp hit) with rfl | rfl
    · exact eu
    · exact ev
  obtain ⟨p, hp⟩ := nonempty
  have support_back {x : Site} (hx : x ∈ support (edge W)) : x ∈ support (edge A) := by
    have path := cy.2.2.1 p (support_sub hp) x hx
    clear hx
    induction path with
    | refl => exact hp
    | @tail t y _ step ih => exact ⟨t, grid_edge_symm (at_vertex ih y step)⟩
  funext x y
  exact propext ⟨sub x y, fun hit => at_vertex (support_back ⟨y, hit⟩) y hit⟩

/-- If the boundary of the part of T outside W is contained in the
cycle bounding W, then T has no cells outside W. -/
theorem outer_fill {T W : Finset Site} (cy : cycle (edge W))
    (sub : ∀ x y, edge (T \ W) x y → edge W x y) : T ⊆ W := by
  apply Finset.sdiff_eq_empty_iff_subset.mp
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro remainder
  have boundary := cycle_subboundary cy sub (rim_nonempty remainder)
  have same := cells_of_boundary boundary
  obtain ⟨p, hp⟩ := remainder
  exact (Finset.mem_sdiff.mp hp).2 (same ▸ hp)

end Lax610153Proofs
