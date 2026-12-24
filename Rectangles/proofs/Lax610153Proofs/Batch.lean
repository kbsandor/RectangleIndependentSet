import Lax610153.Rotate
import Lax610153Proofs.SpineContacts

namespace Lax610153Proofs
open Lax610153.Extensions Lax610153.Rotate Lax610153.Spines
open Lax610153.Combs Lax610153.Definitions Lax610153.Ranking

theorem spine_separate {ι : Type} {S : ι → Segment} {A : Finset ι}
    {B : Box ℝ} {O : Region} {G : Choice} {l r y : ℝ} {i : ι}
    (hs : Admissible S A B O G l r y) (hi : i ∈ A) :
    Separate (spine l r y hs.length_pos) (S i) := by
  constructor
  · apply Set.disjoint_left.mpr
    intro a ha hb
    change a ∈ ({y} : Set ℝ) at ha
    rw [Set.mem_singleton_iff] at ha
    subst a
    exact hs.support (Or.inr (Set.mem_biUnion hi hb))
  · apply Set.disjoint_left.mpr
    intro a ha hb
    change a ∈ ({l, r} : Set ℝ) at ha
    have hab : a ∈ levels (turn ∘ S) A := Set.mem_biUnion hi hb
    rcases Set.mem_insert_iff.mp ha with he | he
    · exact hs.left (Or.inr (he ▸ hab))
    · rw [Set.mem_singleton_iff] at he
      exact hs.right (Or.inr (he ▸ hab))

/-- A new spine and its assigned segments form a diagram with one comb label. -/
theorem batch_diagram {ι : Type} {S : ι → Segment} {B : Box ℝ} {q : State ι}
    {G : Choice} {l r y : ℝ} (n : ℕ) (hv : Valid S B q)
    (hs : Admissible S q.free B q.combs G l r y) :
    Diagram B (batch S (crossings S q.free l r y) n (spine l r y hs.length_pos)) := by
  let s := spine l r y hs.length_pos
  let H := crossings S q.free l r y
  have rodCases {j : Rod} (hj : j ∈ batch S H n s) :
      j = ⟨n, s⟩ ∨ ∃ i ∈ H, Rod.mk n (S i) = j := Set.mem_insert_iff.mp hj
  have tooth {i : ι} (hi : i ∈ H) : i ∈ q.free ∧ Crosses (S i) l r y :=
    mem_crossings.mp hi
  have label {j : Rod} (hj : j ∈ batch S H n s) : j.label = n := by
    rcases rodCases hj with rfl | ⟨_, _, rfl⟩ <;> rfl
  refine ⟨H.finite_toSet.image _ |>.insert _, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases rodCases hj with rfl | ⟨i, hi, rfl⟩
    · exact hs.inside
    · exact hv.input.inside i (tooth hi).1
  · intro j hj k hk hjk
    rcases rodCases hj with rfl | ⟨i, hi, rfl⟩ <;>
      rcases rodCases hk with rfl | ⟨i', hi', rfl⟩
    · exact (hjk rfl).elim
    · exact spine_separate hs (tooth hi').1
    · have sep := spine_separate hs (tooth hi).1
      exact ⟨sep.1.symm, sep.2.symm⟩
    · have distinct : i ≠ i' := fun he => hjk (by rw [he])
      exact ⟨hv.input.distinctY (tooth hi).1 (tooth hi').1 distinct,
        hv.input.distinctX (tooth hi).1 (tooth hi').1 distinct⟩
  · intro j hj k hk hjk
    exact (hjk ((label hj).trans (label hk).symm)).elim
  · intro j hj k hk _ hdir
    rcases rodCases hj with rfl | ⟨i, hi, rfl⟩ <;>
      rcases rodCases hk with rfl | ⟨i', hi', rfl⟩
    · exact (hdir rfl).elim
    · exact (tooth hi').2.2.1
    · exact (tooth hi).2.2.2
    · exact (hdir ((tooth hi).2.1.trans (tooth hi').2.1.symm)).elim

end Lax610153Proofs
