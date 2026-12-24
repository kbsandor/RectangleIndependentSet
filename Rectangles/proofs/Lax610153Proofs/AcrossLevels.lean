import Lax610153.Levels
import Lax610153Proofs.SpentStep
import Lax610153Proofs.SpendSum

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Definitions Lax610153.Spines Lax610153.Extensions
open Lax610153.Combs Lax610153.Transfer Lax610153.Predecessor Lax610153.Subdivision
open Lax610153.Update Lax610153.Required Lax610153.Versions Lax610153.Levels
open Lax610153.Deletions

variable {ι α : Type} [DecidableEq ι] [LinearOrder α] {S : ι → Segment} {B : Cell}
variable {g : Rules ι} {d m s : ℕ} {policy : Policy S B m s α}
variable {h k t : Level S B m s} {ds : List ℕ} {total : ℕ}

private theorem loses_free {a b : State ι} (p : Relation.ReflTransGen (Step S B g d) a b) :
    b.free ⊆ a.free := by
  induction p with
  | refl => exact Finset.Subset.refl _
  | @tail y z path step ih =>
    have sub : z.free ⊆ y.free := by
      rcases step with ⟨l,r,t,_,_,eq⟩ | ⟨l,r,t,_,_,eq⟩
      · rw [eq]
        exact Finset.sdiff_subset
      · change (flipState z).free ⊆ (flipState y).free
        rw [eq]
        exact Finset.sdiff_subset
    exact Finset.Subset.trans sub ih

/-- The unpaired teeth in every version are charged only for their
first assignment or for a missed arm at the current level. -/
theorem charge_level (step : Advance g policy h d k) :
    k.q.free ⊆ h.q.free ∧
    s * (∑ v, missing k v) ≤ s * (∑ v, missing h v) +
      (2*s+5*m) * (h.q.free.card - k.q.free.card) + (s*m*64) * k.A.M.ncard := by
  have sub := loses_free step.path
  refine ⟨sub,?_⟩
  rcases step.result with ⟨rfl,empty⟩ | ⟨N,G,H,J,L,geom,pr,_⟩
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have bound := pr.loss
  rw [Finset.card_sdiff_of_subset sub] at bound
  exact spend_sum (missing h) (missing k) _
    (spent_step step.marks geom pr) bound

theorem charge_levels (run : Run g policy h ds k total) :
    k.q.free ⊆ h.q.free ∧
    s * (∑ v, missing k v) ≤ s * (∑ v, missing h v) +
      (2*s+5*m) * (h.q.free.card - k.q.free.card) + (s*m*64) * total := by
  induction run with
  | nil => exact ⟨Finset.Subset.refl _,by simp⟩
  | @cons a b c d ds t step rest ih =>
    obtain ⟨ab,first⟩ := charge_level step
    have one := Finset.card_le_card ab
    have two := Finset.card_le_card ih.1
    have drop : a.q.free.card - c.q.free.card =
        a.q.free.card - b.q.free.card + (b.q.free.card - c.q.free.card) := by omega
    refine ⟨Finset.Subset.trans ih.1 ab,?_⟩
    rw [drop,Nat.mul_add,Nat.mul_add]
    have tail := ih.2
    omega

/-- Choose one version for the entire sequence. The geometric term
here charges only arms lost in the panel construction. -/
theorem best_schedule_version (hm : 0 < m) (empty : Initial h.A h.book)
    (run : Run g policy h ds k total) :
    ∃ v : Fin m, (s*m) * missing k v ≤ (2*s + 5*m) *
      (h.q.free.card - k.q.free.card) + (s*m*64) * total := by
  obtain ⟨v,le⟩ := best_spent hm (missing k)
  have zero : ∀ v, missing h v = 0 := by simp [missing,empty.rods]
  have bound := (charge_levels run).2
  simp only [zero,Finset.sum_const_zero,Nat.mul_zero,Nat.zero_add] at bound
  exact ⟨v,by rw [Nat.mul_assoc]; exact (Nat.mul_le_mul_left _ le).trans bound⟩

end Lax610153Proofs
