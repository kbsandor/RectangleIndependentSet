import Lax610153Proofs.RimSeparator
import Mathlib.Data.Fintype.Card

/-!
# Balancing a finite family with a bag

Assign each vertex to one bag containing it. At a bag node, direct an
edge toward a branch if that branch contains more than half the assigned
vertices. All remaining graph paths stay within one branch at a sink.
-/

namespace Lax610153Proofs

open Lax610153.PlanarBags SimpleGraph
open scoped Classical

private noncomputable abbrev branchSide {N α : Type} (T : SimpleGraph N) (home : α → N)
    (V : Finset α) (z w : N) : Finset α :=
  V.filter fun x => (T.deleteEdges {s(z,w)}).Reachable w (home x)

private theorem opposite_sides_disjoint {N α : Type} {T : SimpleGraph N}
    (tree : T.IsTree) (home : α → N) (V : Finset α)
    {z w : N} (adj : T.Adj z w) :
    Disjoint (branchSide T home V z w) (branchSide T home V w z) := by
  rw [Finset.disjoint_left]
  intro x left right
  have r := (Finset.mem_filter.mp right).2
  rw [show ({s(w,z)} : Set (Sym2 N)) = {s(z,w)} by rw [Sym2.eq_swap]] at r
  exact (tree_edge_components tree adj (home x)).2 ⟨r, (Finset.mem_filter.mp left).2⟩

/-- An asymmetric orientation of some edges of a finite tree has a sink. -/
private theorem tree_sink {N : Type} [Finite N] {T : SimpleGraph N}
    (tree : T.IsTree) (arrow : N → N → Prop)
    (along : ∀ ⦃x y⦄, arrow x y → T.Adj x y)
    (asymm : ∀ ⦃x y⦄, arrow x y → ¬arrow y x) :
    ∃ z, ∀ w, ¬arrow z w := by
  classical
  let : Fintype N := Fintype.ofFinite N
  by_contra! noSink
  have walk (n : ℕ) : ∃ x y : N, ∃ p : T.Walk x y,
      p.IsPath ∧ p.length = n ∧ ∀ d ∈ p.darts, arrow d.snd d.fst := by
    induction n with
    | zero =>
      obtain ⟨z⟩ := tree.connected.nonempty
      exact ⟨z, z, .nil, by simp⟩
    | succ n ih =>
      obtain ⟨x, y, p, simple, len, directed⟩ := ih
      obtain ⟨w, toward⟩ := noSink x
      have edge := along toward
      have avoid : w ∉ p.support := by
        intro hit
        have hw := tree.isAcyclic.eq_snd_of_adj_start simple edge hit
        cases p with
        | nil => exact edge.ne.symm (by simpa using hit)
        | @cons x u y first tail =>
          have forbidden : arrow u x := directed (Dart.mk (x, u) first) (by simp)
          have wu : w = u := by simpa using hw
          rw [wu] at toward
          exact asymm toward forbidden
      exact ⟨w, y, .cons edge.symm p, (Walk.cons_isPath_iff _ _).mpr ⟨simple, avoid⟩,
        by simp [len], by simpa [toward] using directed⟩
  obtain ⟨x, y, p, simple, len, _⟩ := walk (Fintype.card N)
  have count := Finset.card_le_univ (s := p.support.toFinset)
  rw [List.toFinset_card_of_nodup simple.support_nodup, p.length_support, len] at count
  omega

private theorem balanced_location {N α : Type} [Finite N] {T : SimpleGraph N}
    (tree : T.IsTree) (home : α → N) (V : Finset α) :
    ∃ z, ∀ w, T.Adj z w → 2 * (branchSide T home V z w).card ≤ V.card := by
  let arrow (z w : N) := T.Adj z w ∧ V.card < 2 * (branchSide T home V z w).card
  have asymm {z w : N} (zw : arrow z w) (wz : arrow w z) : False := by
    have disj := opposite_sides_disjoint tree home V zw.1
    have bound : (branchSide T home V z w ∪ branchSide T home V w z).card ≤ V.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint disj] at bound
    have left := zw.2
    have right := wz.2
    omega
  obtain ⟨z, sink⟩ := tree_sink tree arrow (by intro _ _ h; exact h.1)
    (by intro _ _ zw wz; exact asymm zw wz)
  exact ⟨z, fun w edge => Nat.le_of_not_gt (fun large => sink w ⟨edge, large⟩)⟩

private theorem first_branch {N : Type} {T : SimpleGraph N} (tree : T.IsTree)
    {z u : N} (ne : u ≠ z) :
    ∃ w, T.Adj z w ∧ (T.deleteEdges {s(z,w)}).Reachable w u := by
  obtain ⟨p, simple⟩ := (tree.connected z u).exists_isPath
  cases p with
  | nil => exact (ne rfl).elim
  | @cons z w u edge p =>
    obtain ⟨_, avoids⟩ := (Walk.cons_isPath_iff edge p).mp simple
    exact ⟨w, edge, reachable_deleteEdges_iff_exists_walk.mpr
      ⟨p, fun used => avoids (p.fst_mem_support_of_mem_edges used)⟩⟩

/-- Some bag leaves every component of the selected graph with at most half
of its original selected vertices. -/
theorem bag_balance {N α : Type} [Finite N] [DecidableEq α]
    {G : SimpleGraph α} {T : SimpleGraph N} {bag : N → Finset α}
    (dec : RimTreeDecomposition G T bag) (cover : ∀ x, ∃ z, x ∈ bag z)
    (V : Finset α) (_h : V.Nonempty) :
    ∃ z, ∀ x, x ∈ V \ bag z →
      2 * ((V \ bag z).filter (fun y => Relation.ReflTransGen
        (fun u v => u ∈ V \ bag z ∧ v ∈ V \ bag z ∧ G.Adj u v) x y)).card ≤ V.card := by
  classical
  choose home assigned using cover
  obtain ⟨z, balanced⟩ := balanced_location dec.tree home V
  refine ⟨z, ?_⟩
  intro x outside
  have notHome : home x ≠ z := fun eq => (Finset.mem_sdiff.mp outside).2 (eq ▸ assigned x)
  obtain ⟨w, edge, side⟩ := first_branch dec.tree notHome
  have remains {y : α} (path : Relation.ReflTransGen
      (fun u v => u ∈ V \ bag z ∧ v ∈ V \ bag z ∧ G.Adj u v) x y) :
      (T.deleteEdges {s(z,w)}).Reachable w (home y) := by
    induction path with
    | refl => exact side
    | @tail u v _ step ih =>
      by_contra h
      obtain ⟨hu, hv, adjacent⟩ := step
      have other := (tree_edge_components dec.tree edge (home v)).1.resolve_right h
      rcases incident_bag_separator dec assigned edge adjacent (Or.inr ⟨ih, other⟩) with a | b
      · exact (Finset.mem_sdiff.mp hu).2 a.1
      · exact (Finset.mem_sdiff.mp hv).2 b.1
  have sub : (V \ bag z).filter (fun y => Relation.ReflTransGen
        (fun u v => u ∈ V \ bag z ∧ v ∈ V \ bag z ∧ G.Adj u v) x y) ⊆
      branchSide T home V z w := by
    intro y hy
    obtain ⟨inside, path⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp inside).1, remains path⟩
  exact (Nat.mul_le_mul_left 2 (Finset.card_le_card sub)).trans (balanced w edge)

end Lax610153Proofs
