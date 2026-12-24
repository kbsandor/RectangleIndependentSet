import Lax610153Proofs.ChainCount
import Lax610153.Groups

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Sectors Lax610153.Mixed

variable {F : Finset Cell} {G : Set Cell} {L : Cell → Labels}

theorem join_symmetric (L : Cell → Labels) : ∀ ⦃R Q⦄, Join L R Q → Join L Q R := by
  rintro R Q ⟨ne, d, e, hd, he, eq⟩
  exact ⟨ne.symm, e, d, he, hd, eq.symm⟩

theorem chain_exit_bound (sub : G ⊆ (F : Set Cell))
    (exits : ∀ C ∈ chains G (Join L), ∃ R ∈ C, ∃ Q ∈ (F : Set Cell) \ G, Join L R Q)
    (unique : ∀ R ∈ F, ∀ Q ∈ F, ∀ T ∈ F, ∀ d e a : Dir,
      MixedAt (L R) d → R ≠ Q → R ≠ T →
      corner R d = corner Q e → corner R d = corner T a → Q = T) :
    (chains G (Join L)).ncard ≤ 4 * ((F : Set Cell) \ G).ncard := by
  classical
  let K : Set Incidence := ((F : Set Cell) \ G) ×ˢ (Set.univ : Set Dir)
  have finiteK : K.Finite := F.finite_toSet.sdiff.prod (Set.toFinite _)
  let candidate (i : Incidence) (R : Cell) : Prop :=
    R ∈ F ∧ i.1 ≠ R ∧ ∃ d, corner i.1 i.2 = corner R d
  let next (i : Incidence) : Cell :=
    if h : ∃ R, candidate i R then h.choose else i.1
  have meets (C : Set Cell) (hc : C ∈ chains G (Join L)) :
      ∃ i ∈ K, next i ∈ C := by
    obtain ⟨R, hRC, Q, hQ, ne, d, e, _, he, hcorner⟩ := exits C hc
    have hR : R ∈ F := by
      apply sub
      obtain ⟨z, _, rfl⟩ := hc
      exact hRC.1
    have witness : ∃ T, candidate (Q, e) T := ⟨R, hR, ne.symm, d, hcorner.symm⟩
    have next_eq : next (Q, e) = R := by
      dsimp only [next]
      rw [dif_pos witness]
      obtain ⟨hT, hne, a, ha⟩ := witness.choose_spec
      exact unique Q hQ.1 witness.choose hT R hR e a d he hne ne.symm ha hcorner.symm
    exact ⟨(Q, e), ⟨hQ, Set.mem_univ e⟩, next_eq ▸ hRC⟩
  have bound := chains_bound (join_symmetric L) finiteK next meets
  have dirCard : (Set.univ : Set Dir).ncard = 4 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_prod]
  simpa only [K, Set.ncard_prod, dirCard, Nat.mul_comm] using bound

end Lax610153Proofs
