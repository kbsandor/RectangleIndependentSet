import Lax610153.Regions
import Lax610153Proofs.MarkSelection
import Mathlib.Order.Preorder.Chain

namespace Lax610153Proofs
open Lax610153.Definitions

/-- Choose cut parameters by the inclusion order of the attained prefixes.
Each mark belongs to the frontier at its own event, so lying in the interior
or exterior of a chosen prefix determines its strict event order. -/
theorem mark_boundaries {ι : Type} (M : Finset ι) (x : ι → Point) (t : ι → ℝ)
    (F : ℝ → Region) (nested : ∀ a b, F a ⊆ F b ∨ F b ⊆ F a)
    (closed : ∀ a, IsClosed (F a)) (front : ∀ i ∈ M, x i ∈ frontier (F (t i)))
    {G : ℕ} (hG : 0 < G) :
    ∃ U : Finset ℝ, (∀ u ∈ U, ∃ i ∈ M, t i = u) ∧ G * U.card ≤ M.card ∧
      ∀ T : Finset ι, T ⊆ M →
        (∀ u ∈ U, (∀ i ∈ T, x i ∈ interior (F u)) ∨ (∀ i ∈ T, x i ∉ F u)) →
        T.card < G := by
  classical
  let E := (Set.range F)
  have chain : IsChain (· ≤ ·) E := by
    rintro P ⟨a, rfl⟩ Q ⟨b, rfl⟩ _
    exact nested a b
  let : LinearOrder E := chain.linearOrder
  let event (i : ι) : E := ⟨F (t i), ⟨t i, rfl⟩⟩
  obtain ⟨V, support, size, gap⟩ := mark_selection_separated M event hG
  let representative (P : (↑V : Set E)) := Classical.choose (support P.val P.property)
  have mem (P : (↑V : Set E)) : representative P ∈ M :=
    (Classical.choose_spec (support P.val P.property)).1
  have same (P : (↑V : Set E)) : F (t (representative P)) = P.val.val :=
    congrArg (fun Q : E => Q.val) (Classical.choose_spec (support P.val P.property)).2
  let U := V.attach.image (fun P => t (representative P))
  refine ⟨U, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨representative P, mem P, rfl⟩
  · have count : U.card ≤ V.card := Finset.card_image_le.trans (by simp)
    exact (Nat.mul_le_mul_left _ count).trans size
  · intro T subset sides
    apply gap T subset
    intro P hP
    let Q : (↑V : Set E) := ⟨P, hP⟩
    have cut_mem : t (representative Q) ∈ U :=
      Finset.mem_image.mpr ⟨Q, Finset.mem_attach _ _, rfl⟩
    rcases sides _ cut_mem with inside | outside
    · left
      intro i hi
      apply lt_of_not_ge
      intro le
      have included : F (t (representative Q)) ⊆ F (t i) := by
        rw [same Q]
        exact le
      exact (front i (subset hi)).2 (interior_mono included (inside i hi))
    · right
      intro i hi
      apply lt_of_not_ge
      intro le
      have included : F (t i) ⊆ F (t (representative Q)) := by
        rw [same Q]
        exact le
      have member : x i ∈ F (t i) := (closed (t i)).frontier_subset (front i (subset hi))
      exact outside i hi (included member)

end Lax610153Proofs
