import Lax610153.CellGrid

namespace Lax610153Proofs

open Lax610153.CellGrid
open scoped Classical

private theorem cell_neighbor_symm {p q : Site} (h : neighbor p q) : neighbor q p := by
  unfold neighbor at *
  tauto

/-- Grow a linked family one cell at a time, giving each new cell its
insertion rank and choosing its parent among earlier cells. -/
private theorem local_cell_parents (W : Finset Site) (conn : linked W) {r : Site}
    (hr : r ∈ W) :
    ∃ (prev : Site → Site) (rank : Site → ℕ), ∀ p ∈ W, rank p < W.card ∧
      (p ≠ r → prev p ∈ W ∧ neighbor p (prev p) ∧ rank (prev p) < rank p) := by
  classical
  let good (T : Finset Site) (prev : Site → Site) (rank : Site → ℕ) :=
    ∀ p ∈ T, rank p < T.card ∧
      (p ≠ r → prev p ∈ T ∧ neighbor p (prev p) ∧ rank (prev p) < rank p)
  have grow (n : ℕ) : ∀ T : Finset Site, T ⊆ W → r ∈ T → W.card - T.card = n →
      ∀ prev rank, good T prev rank → ∃ prev' rank', good W prev' rank' := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T sub rootIn distance prev rank valid
      by_cases done : T = W
      · exact ⟨prev, rank, done ▸ valid⟩
      obtain ⟨p, hp, q, hq, fresh, common⟩ := conn T sub ⟨r, rootIn⟩ done
      let U := insert q T
      have subU : U ⊆ W := Finset.insert_subset_iff.mpr ⟨hq, sub⟩
      have cardU : U.card = T.card + 1 := Finset.card_insert_of_notMem fresh
      have le := Finset.card_le_card subU
      have smaller : W.card - U.card < n := by omega
      let next (b : Site) := if b = q then p else prev b
      let stepRank (b : Site) := if b = q then T.card else rank b
      have goodU : good U next stepRank := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | inT
        · have eq : stepRank b = T.card := by simp [stepRank]
          have pointsTo : next b = p := by simp [next]
          have pNe : p ≠ b := fun e => fresh (e ▸ hp)
          have pOld : stepRank p = rank p := if_neg pNe
          refine ⟨by rw [eq, cardU]; omega, fun _ => ?_⟩
          rw [pointsTo, eq, pOld]
          exact ⟨Finset.mem_insert_of_mem hp, cell_neighbor_symm common, (valid p hp).1⟩
        · have bne : b ≠ q := fun e => fresh (e ▸ inT)
          have eq : stepRank b = rank b := by simp [stepRank, bne]
          have pointsTo : next b = prev b := by simp [next, bne]
          have old := valid b inT
          refine ⟨by rw [eq, cardU]; omega, fun ne => ?_⟩
          obtain ⟨hprev, edge, decrease⟩ := old.2 ne
          have prevNe : prev b ≠ q := fun e => fresh (e ▸ hprev)
          rw [pointsTo, eq, show stepRank (prev b) = rank (prev b) by simp [stepRank, prevNe]]
          exact ⟨Finset.mem_insert_of_mem hprev, edge, decrease⟩
      exact ih _ smaller U subU (Finset.mem_insert_of_mem rootIn) rfl next stepRank goodU
  have seed : good {r} id (fun _ => 0) := by
    intro p hp
    have same := Finset.mem_singleton.mp hp
    exact ⟨by simp, fun ne => (ne same).elim⟩
  exact grow _ {r} (Finset.singleton_subset_iff.mpr hr)
    (Finset.mem_singleton_self r) rfl id (fun _ => 0) seed

/-- Give the cells a rooted parent structure that stays in a tile except
when taking its specified link into the parent tile. Tile levels dominate
the local insertion ranks. -/
theorem cell_parents {α : Type} [Finite α] (W : Finset Site) (tag : Site → α)
    (root : α) (parent : α → α) (level : α → ℕ)
    (down : ∀ x, x ≠ root → level (parent x) < level x)
    (blocks : ∀ x, (W.filter (fun p => tag p = x)).Nonempty ∧ linked (W.filter (fun p => tag p = x)))
    (links : ∀ x, x ≠ root → ∃ u ∈ W, ∃ v ∈ W,
      tag u = x ∧ tag v = parent x ∧ neighbor u v) :
    ∃ (r : Site) (prev : Site → Site) (ht : Site → ℕ),
      r ∈ W ∧ tag r = root ∧
      ∀ p ∈ W, p ≠ r → prev p ∈ W ∧ neighbor p (prev p) ∧ ht (prev p) < ht p ∧
        (tag (prev p) = tag p ∨ (tag p ≠ root ∧ tag (prev p) = parent (tag p))) := by
  classical
  let cells (x : α) := W.filter fun p => tag p = x
  have roots (x : α) : ∃ r v : Site, r ∈ cells x ∧
      (x ≠ root → v ∈ W ∧ tag v = parent x ∧ neighbor r v) := by
    by_cases atRoot : x = root
    · obtain ⟨r, hr⟩ := (blocks x).1
      exact ⟨r, r, hr, fun ne => (ne atRoot).elim⟩
    · obtain ⟨r, hr, v, hv, rx, vx, edge⟩ := links x atRoot
      exact ⟨r, v, Finset.mem_filter.mpr ⟨hr, rx⟩, fun _ => ⟨hv, vx, edge⟩⟩
  choose entry exit entryMem leave using roots
  have build (x : α) := local_cell_parents (cells x) (blocks x).2 (entryMem x)
  choose insidePrev rank localData using build
  let prev (p : Site) := if p = entry (tag p) then exit (tag p) else insidePrev (tag p) p
  let ht (p : Site) := level (tag p) * (W.card + 1) + rank (tag p) p
  have tagEntry (x : α) : entry x ∈ W ∧ tag (entry x) = x := Finset.mem_filter.mp (entryMem x)
  have belongs (p : Site) (hp : p ∈ W) : p ∈ cells (tag p) :=
    Finset.mem_filter.mpr ⟨hp, rfl⟩
  have rankBound (p : Site) (hp : p ∈ W) : rank (tag p) p < W.card + 1 :=
    ((localData (tag p) p (belongs p hp)).1.trans_le (Finset.card_filter_le _ _)).trans_le
      (Nat.le_add_right _ _)
  refine ⟨entry root, prev, ht, (tagEntry root).1, (tagEntry root).2, ?_⟩
  intro p hp notRoot
  by_cases atEntry : p = entry (tag p)
  · have notRootTile : tag p ≠ root := fun eq => notRoot (atEntry.trans (congrArg entry eq))
    obtain ⟨inW, tagOut, adjacent⟩ := leave (tag p) notRootTile
    have prevEq : prev p = exit (tag p) := if_pos atEntry
    have depth : level (tag (exit (tag p))) < level (tag p) := by
      rw [tagOut]
      exact down (tag p) notRootTile
    have decrease : ht (exit (tag p)) < ht p := by
      calc
        _ < level (tag (exit (tag p))) * (W.card + 1) + (W.card + 1) :=
          Nat.add_lt_add_left (rankBound _ inW) _
        _ = (level (tag (exit (tag p))) + 1) * (W.card + 1) := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ level (tag p) * (W.card + 1) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_iff.mpr depth)
        _ ≤ _ := Nat.le_add_right _ _
    have edge : neighbor p (exit (tag p)) :=
      (congrArg (fun t => neighbor t (exit (tag p))) atEntry).mpr adjacent
    rw [prevEq]
    exact ⟨inW, edge, decrease, Or.inr ⟨notRootTile, tagOut⟩⟩
  · obtain ⟨prevMem, adjacent, decrease⟩ := (localData (tag p) p (belongs p hp)).2 atEntry
    obtain ⟨inW, sameTag⟩ := Finset.mem_filter.mp prevMem
    have prevEq : prev p = insidePrev (tag p) p := if_neg atEntry
    have descending : ht (insidePrev (tag p) p) < ht p := by
      change level (tag (insidePrev (tag p) p)) * (W.card + 1) +
        rank (tag (insidePrev (tag p) p)) (insidePrev (tag p) p) <
        level (tag p) * (W.card + 1) + rank (tag p) p
      rw [sameTag]
      exact Nat.add_lt_add_left decrease _
    rw [prevEq]
    exact ⟨inW, adjacent, descending, Or.inl sameTag⟩

end Lax610153Proofs
