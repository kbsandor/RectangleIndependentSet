import Lax610153.Traversals
import Lax610153Proofs.ProjectWalks

namespace Lax610153Proofs
open Lax610153.Copies Lax610153.TimeRanges Lax610153.Walks Lax610153.Traversals

variable {P E : Lax610153.Walks.System}

private theorem journey_append_edge {i : ℕ} {x y z : Tick} (h : journey P i x y)
    (step : P y (other z)) : journey P (i + 1) x z := by
  induction i generalizing x with
  | zero =>
    change x = y at h
    subst x
    exact ⟨z, step, rfl⟩
  | succ i ih =>
    obtain ⟨u, xu, run⟩ := h
    exact ⟨u, xu, ih run⟩

private theorem journey_reversed (symm : ∀ x y, P x y → P y x)
    {i : ℕ} {x y : Tick} (h : journey P i x y) : journey P i (other y) (other x) := by
  induction i generalizing x with
  | zero =>
    change x = y at h
    exact congrArg other h.symm
  | succ i ih =>
    obtain ⟨u, xu, run⟩ := h
    exact journey_append_edge (ih run) (by rw [other_other]; exact symm _ _ xu)

/-- Reversing the old walk reverses both new traversals and exchanges their order. -/
theorem jump_reverse (p : Paired P) (e : Paired E) {a b : Edge} (j : jump P E a b) :
    jump P E (rev b) (rev a) := by
  obtain ⟨ha, hb, k, run⟩ := j
  have symmetric (x y : Tick) (h : old P E x y) : old P E y x :=
    ⟨p.reverse _ _ h.1, fun revEdge => h.2 (e.reverse _ _ revEdge)⟩
  refine ⟨e.reverse _ _ hb, e.reverse _ _ ha, k, ?_⟩
  simpa only [rev, other_other] using journey_reversed symmetric run

private theorem no_old_departure (p : Paired P) (sub : ∀ x y, E x y → P x y)
    {x y : Tick} (new : ∃ t, E x t) (h : old P E x y) : False := by
  obtain ⟨t, ht⟩ := new
  have eq := p.matching.1 x y t h.1 (sub x t ht)
  exact h.2 (eq.symm ▸ ht)

/-- Two old runs from the same departure to a new edge have the same length
and endpoint. In particular, neither run can continue past the other's stop. -/
theorem jump_length (p : Paired P) (_e : Paired E) (sub : ∀ x y, E x y → P x y)
    {x y z : Tick} {i j : ℕ} (hy : ∃ t, E y t) (hz : ∃ t, E z t)
    (a : journey (old P E) i x y) (b : journey (old P E) j x z) :
    i = j ∧ y = z := by
  induction i generalizing j x with
  | zero =>
    change x = y at a
    subst x
    cases j with
    | zero => exact ⟨rfl, b⟩
    | succ j =>
      obtain ⟨_, edge, _⟩ := b
      exact (no_old_departure p sub hy edge).elim
  | succ i ih =>
    cases j with
    | zero =>
      change x = z at b
      subst x
      obtain ⟨_, edge, _⟩ := a
      exact (no_old_departure p sub hz edge).elim
    | succ j =>
      obtain ⟨u, xu, runU⟩ := a
      obtain ⟨v, xv, runV⟩ := b
      have same := other_injective (p.matching.1 x _ _ xu.1 xv.1)
      subst v
      obtain ⟨len, endpoint⟩ := ih runU runV
      exact ⟨congrArg Nat.succ len, endpoint⟩

/-- The relation taking one new traversal to the next is a partial bijection. -/
theorem jump_matching (p : Paired P) (e : Paired E) (sub : ∀ x y, E x y → P x y) :
    PartialMatching (jump P E) := by
  have forward (a b c : Edge) (h : jump P E a b) (k : jump P E a c) : b = c := by
    obtain ⟨_, hb, _, runB⟩ := h
    obtain ⟨_, hc, _, runC⟩ := k
    have same := (jump_length p e sub ⟨_, hb⟩ ⟨_, hc⟩ runB runC).2
    exact Prod.ext same (e.matching.1 b.1 b.2 c.2 hb (same.symm ▸ hc))
  refine ⟨forward, ?_⟩
  intro a b c h k
  have same := forward (rev a) (rev b) (rev c) (jump_reverse p e h) (jump_reverse p e k)
  exact Prod.ext (congrArg Prod.snd same) (congrArg Prod.fst same)

end Lax610153Proofs
