import Lax610153.Combs
import Lax610153Proofs.SpineContacts

namespace Lax610153Proofs
open Lax610153.Spines Lax610153.Combs Lax610153.Ranking Lax610153.Definitions

variable {ι : Type} {S : ι → Segment} {A : Finset ι} {B : Box ℝ}
  {q q' : State ι} {G : Choice} {g : Rules ι} {d k : ℕ} {l r y : ℝ}

theorem turn_twice (s : Segment) : turn (turn s) = s := by simp [turn]

theorem turn_points (s : Segment) (p : Point) :
    p ∈ points (turn s) ↔ p.swap ∈ points s := by
  cases p
  cases h : s.vertical <;> simp [points, turn, trace, h, and_comm]

theorem flip_twice (q : State ι) : flipState (flipState q) = q := by
  cases q
  rfl

theorem flip_valid (h : Valid S B q) :
    Valid (turn ∘ S) (flipBox B) (flipState q) := by
  refine ⟨⟨?_, ?_, h.input.distinctX, ?_⟩, h.closed.preimage continuous_swap, ?_⟩
  · intro i hi p hp
    have h' := h.input.inside i hi ((turn_points _ p).mp hp)
    exact ⟨h'.2, h'.1⟩
  · intro i hi j hj ne
    exact Set.disjoint_left.mpr fun {p} pi pj =>
      Set.disjoint_left.mp (h.input.separate hi hj ne)
        ((turn_points _ p).mp pi) ((turn_points _ p).mp pj)
  · simp only [Function.comp_apply, turn_twice]
    exact h.input.distinctY
  · intro i hi
    exact Set.disjoint_left.mpr fun {p} pi po =>
      Set.disjoint_left.mp (h.away i hi) ((turn_points _ p).mp pi) po

theorem initial_valid (h : Free S A B) : Valid S B ⟨A, ∅⟩ :=
  ⟨h, isClosed_empty, fun _ _ => disjoint_bot_right⟩

theorem points_closed (s : Segment) : IsClosed (points s) := by
  unfold points
  split
  · exact isClosed_singleton.prod isClosed_Icc
  · exact isClosed_Icc.prod isClosed_singleton

theorem closed_add_comb {O : Region} (h : IsClosed O)
    (S : ι → Segment) (H : Finset ι) (l r y : ℝ) : IsClosed (addComb S H O l r y) :=
  (h.union (isClosed_Icc.prod isClosed_singleton)).union
    (isClosed_biUnion_finset fun i _ => points_closed (S i))

/-- The entire closed new comb avoids the old combs. -/
theorem comb_disjoint (h : Valid S B q)
    (hs : Admissible S q.free B q.combs G l r y) :
    Disjoint (addComb S (crossings S q.free l r y) ∅ l r y) q.combs := by
  apply Set.disjoint_left.mpr
  rintro p ((hp | hp) | hp) ho
  · exact hp.elim
  · exact Set.disjoint_left.mp hs.avoids hp ho
  · obtain ⟨i, hi, hp⟩ := Set.mem_iUnion₂.mp hp
    exact Set.disjoint_left.mp (h.away i (mem_crossings.mp hi).1) hp ho

variable [DecidableEq ι]

/-- After assigning every crossing, no remaining free segment touches
the spine, an assigned segment, or an older comb. -/
theorem insert_valid (h : Valid S B q)
    (hs : Admissible S q.free B q.combs G l r y) :
    Valid S B (insertComb S q l r y) := by
  have sub : (insertComb S q l r y).free ⊆ q.free := Finset.sdiff_subset
  refine ⟨⟨fun i hi => h.input.inside i (sub hi), ?_, ?_, ?_⟩,
    closed_add_comb h.closed _ _ _ _ _, ?_⟩
  · exact fun _ hi _ hj ne => h.input.separate (sub hi) (sub hj) ne
  · exact fun _ hi _ hj ne => h.input.distinctY (sub hi) (sub hj) ne
  · exact fun _ hi _ hj ne => h.input.distinctX (sub hi) (sub hj) ne
  intro i hi
  have hiA := sub hi
  have rem : i ∉ crossings S q.free l r y := (Finset.mem_sdiff.mp hi).2
  apply Set.disjoint_left.mpr
  rintro ⟨x, z⟩ hp ((ho | ht) | ha)
  · exact Set.disjoint_left.mp (h.away i hiA) hp ho
  · have e : z = y := ht.2
    subst z
    apply rem
    rw [← hs.transverse]
    exact mem_hits.mpr ⟨hiA, x, ht.1, hp⟩
  · obtain ⟨j, hj, pj⟩ := Set.mem_iUnion₂.mp ha
    have ne : i ≠ j := fun eq => rem (eq.symm ▸ hj)
    exact Set.disjoint_left.mp (h.input.separate hiA (mem_crossings.mp hj).1 ne) hp pj

theorem step_valid (h : Valid S B q) (step : Step S B g d q q') : Valid S B q' := by
  rcases step with ⟨_, _, _, hs, _, rfl⟩ | ⟨l, r, y, hs, _, hq⟩
  · exact insert_valid h hs
  · have hv := insert_valid (flip_valid h) hs
    rw [← hq] at hv
    have twice := flip_valid hv
    have e : turn ∘ (turn ∘ S) = S := funext fun _ => turn_twice _
    rw [e, flip_twice] at twice
    exact twice

end Lax610153Proofs
