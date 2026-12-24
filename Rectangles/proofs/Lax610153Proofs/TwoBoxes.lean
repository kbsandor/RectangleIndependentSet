import Lax610153Proofs.BoxRemainder
import Mathlib.Data.Set.Card.Arithmetic

open scoped BigOperators

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Groups Lax610153.Regions Lax610153.Panels

/-- Cut each rectangle independently, retaining the parent rectangle of every resulting piece. -/
private theorem cut_box_family {F : Set Cell} {S : Cell} (fin : F.Finite)
    (good : ∀ Q ∈ F, proper Q) (dis : F.PairwiseDisjoint (fun Q => interior (boxSet Q)))
    (s : proper S) :
    ∃ G : Set Cell, G.Finite ∧ G.ncard ≤ 4 * F.ncard ∧
      (∀ Q ∈ G, proper Q ∧ (∃ P ∈ F, boxSet Q ⊆ boxSet P) ∧
        Disjoint (interior (boxSet Q)) (interior (boxSet S))) ∧
      G.PairwiseDisjoint (fun Q => interior (boxSet Q)) ∧
      (∀ p ∈ area F, p ∈ boxSet S ∨ p ∈ area G) := by
  classical
  have select (P : Cell) : ∃ G : Set Cell, P ∈ F →
      G.Finite ∧ G.ncard ≤ 4 ∧
        (∀ Q ∈ G, proper Q ∧ boxSet Q ⊆ boxSet P ∧
          Disjoint (interior (boxSet Q)) (interior (boxSet S))) ∧
        G.PairwiseDisjoint (fun Q => interior (boxSet Q)) ∧
        (∀ p ∈ boxSet P, p ∈ boxSet S ∨ ∃ Q ∈ G, p ∈ boxSet Q) := by
    by_cases hp : P ∈ F
    · obtain ⟨G, spec⟩ := box_remainder (good P hp) s
      exact ⟨G, fun _ => spec⟩
    · exact ⟨∅, fun h => (hp h).elim⟩
  choose pieces data using select
  let G : Set Cell := ⋃ P ∈ F, pieces P
  refine ⟨G, fin.biUnion (fun P hP => (data P hP).1), ?_, ?_, ?_, ?_⟩
  · calc
      G.ncard ≤ ∑ P ∈ fin.toFinset, (pieces P).ncard := by
        simpa only [G, fin.mem_toFinset] using fin.toFinset.set_ncard_biUnion_le pieces
      _ ≤ ∑ _ ∈ fin.toFinset, 4 :=
        Finset.sum_le_sum fun P hP => (data P (fin.mem_toFinset.mp hP)).2.1
      _ = 4 * F.ncard := by simp [Set.ncard_eq_toFinset_card F fin, Nat.mul_comm]
  · intro Q hQ
    obtain ⟨P, hP, part⟩ := Set.mem_iUnion₂.mp hQ
    obtain ⟨size, sub, away⟩ := (data P hP).2.2.1 Q part
    exact ⟨size, ⟨P, hP, sub⟩, away⟩
  · intro Q hQ T hT different
    obtain ⟨P, hP, partQ⟩ := Set.mem_iUnion₂.mp hQ
    obtain ⟨W, hW, partT⟩ := Set.mem_iUnion₂.mp hT
    by_cases eq : P = W
    · subst W
      exact (data P hP).2.2.2.1 partQ partT different
    · exact (dis hP hW eq).mono
        (interior_mono ((data P hP).2.2.1 Q partQ).2.1)
        (interior_mono ((data W hW).2.2.1 T partT).2.1)
  · intro p hp
    obtain ⟨P, hP, inside⟩ := Set.mem_iUnion₂.mp hp
    rcases (data P hP).2.2.2.2 p inside with inS | ⟨Q, hQ, inQ⟩
    · exact Or.inl inS
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨Q, Set.mem_iUnion₂.mpr ⟨P, hP, hQ⟩, inQ⟩)

/-- Two protected boxes leave at most sixteen pieces per original rectangle. -/
theorem two_boxes {F : Set Cell} {R S : Cell} (fin : F.Finite) (count : F.ncard ≤ 2)
    (good : ∀ Q ∈ F, proper Q) (dis : F.PairwiseDisjoint (fun Q => interior (boxSet Q)))
    (r : proper R) (s : proper S) :
    ∃ G : Set Cell, G.Finite ∧ G.ncard ≤ 32 ∧
      (∀ Q ∈ G, proper Q ∧ boxSet Q ⊆ area F ∧
        Disjoint (interior (boxSet Q)) (interior (boxSet R)) ∧
        Disjoint (interior (boxSet Q)) (interior (boxSet S))) ∧
      G.PairwiseDisjoint (fun Q => interior (boxSet Q)) ∧
      (∀ p ∈ area F, p ∈ boxSet R ∨ p ∈ boxSet S ∨ p ∈ area G) := by
  obtain ⟨A, afin, acount, asafe, adis, acov⟩ := cut_box_family fin good dis r
  obtain ⟨G, gfin, gcount, gsafe, gdis, gcov⟩ :=
    cut_box_family afin (fun P hP => (asafe P hP).1) adis s
  refine ⟨G, gfin, by omega, ?_, gdis, ?_⟩
  · intro Q hQ
    obtain ⟨size, ⟨P, hP, subQ⟩, awayS⟩ := gsafe Q hQ
    obtain ⟨_, ⟨W, hW, subP⟩, awayR⟩ := asafe P hP
    exact ⟨size, fun p hp => Set.mem_iUnion₂.mpr ⟨W, hW, subP (subQ hp)⟩,
      awayR.mono (interior_mono subQ) Set.Subset.rfl, awayS⟩
  · intro p hp
    exact (acov p hp).imp_right (gcov p)

end Lax610153Proofs
