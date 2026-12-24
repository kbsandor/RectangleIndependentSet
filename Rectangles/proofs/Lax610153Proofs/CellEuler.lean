import Lax610153.CellGrid
import Mathlib.Data.Finset.Max

namespace Lax610153Proofs

open Lax610153.CellGrid

private def crossing {α : Type} (T : Finset α) (p q : α) : Prop :=
  (p ∈ T ∧ q ∉ T) ∨ (q ∈ T ∧ p ∉ T)

/-- Grow a set of reached vertices, charging each new vertex to an edge
that had not previously had both endpoints reached. -/
private theorem crossing_card {α β : Type} (W : Finset α) (E : Finset β)
    (ends : β → α × α)
    (endpoint : ∀ e ∈ E, (ends e).1 ∈ W ∧ (ends e).2 ∈ W)
    (everyCut : ∀ T : Finset α, T ⊆ W → T.Nonempty → T ≠ W →
      ∃ e ∈ E, crossing T (ends e).1 (ends e).2) : W.card ≤ E.card + 1 := by
  classical
  let remaining (T : Finset α) :=
    E.filter fun e => ¬ ((ends e).1 ∈ T ∧ (ends e).2 ∈ T)
  have grow (n : ℕ) : ∀ T : Finset α, T ⊆ W → T.Nonempty → W.card - T.card = n →
      W.card ≤ T.card + (remaining T).card := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T sub nonempty distance
      by_cases eq : T = W
      · exact eq ▸ Nat.le_add_right T.card (remaining T).card
      obtain ⟨e, he, across⟩ := everyCut T sub nonempty eq
      obtain ⟨q, hq, outside, reached⟩ :
          ∃ q ∈ W, q ∉ T ∧ (ends e).1 ∈ insert q T ∧ (ends e).2 ∈ insert q T := by
        rcases across with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
        · exact ⟨(ends e).2, (endpoint e he).2, h₂,
            Finset.mem_insert_of_mem h₁, Finset.mem_insert_self _ _⟩
        · exact ⟨(ends e).1, (endpoint e he).1, h₁,
            Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h₂⟩
      let U := insert q T
      have subU : U ⊆ W := Finset.insert_subset_iff.mpr ⟨hq, sub⟩
      have cardU : U.card = T.card + 1 := Finset.card_insert_of_notMem outside
      have cardW := Finset.card_le_card subU
      have smaller : W.card - U.card < n := by omega
      have fromStep : W.card ≤ U.card + (remaining U).card :=
        ih (W.card - U.card) smaller U subU ⟨q, Finset.mem_insert_self _ _⟩ rfl
      have taken : e ∈ remaining T := by
        refine Finset.mem_filter.mpr ⟨he, ?_⟩
        rcases across with ⟨_, notRight⟩ | ⟨_, notLeft⟩
        · exact fun inside => notRight inside.2
        · exact fun inside => notLeft inside.1
      have remSub : remaining U ⊆ (remaining T).erase e := by
        intro f hf
        obtain ⟨hfE, notBoth⟩ := Finset.mem_filter.mp hf
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hfE, ?_⟩⟩
        · rintro rfl
          exact notBoth reached
        · exact fun ⟨left, right⟩ =>
            notBoth ⟨Finset.mem_insert_of_mem left, Finset.mem_insert_of_mem right⟩
      have payment : (remaining U).card + 1 ≤ (remaining T).card := by
        rw [← Finset.card_erase_add_one taken]
        exact Nat.add_le_add_right (Finset.card_le_card remSub) 1
      omega
  by_cases nonempty : W.Nonempty
  · obtain ⟨p, hp⟩ := nonempty
    have seed : ({p} : Finset α) ⊆ W := Finset.singleton_subset_iff.mpr hp
    have seedBound := grow _ {p} seed ⟨p, Finset.mem_singleton_self _⟩ rfl
    have remBound : (remaining {p}).card ≤ E.card := Finset.card_filter_le _ _
    rw [Finset.card_singleton] at seedBound
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

private def retained (W : Finset Site) : Finset Site :=
  upwards W \ (filled W).image east

private def edgeEnds : Site ⊕ Site → Site × Site
  | .inl p => (p, east p)
  | .inr p => (p, north p)

private theorem retained_crossing {W T : Finset Site} (h : linked W)
    (sub : T ⊆ W) (nonempty : T.Nonempty) (neq : T ≠ W) :
    ∃ e ∈ (across W).disjSum (retained W),
      crossing T (edgeEnds e).1 (edgeEnds e).2 := by
  classical
  by_cases horizontal : ∃ p ∈ across W, crossing T p (east p)
  · obtain ⟨p, hp, split⟩ := horizontal
    exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, split⟩
  have vertical : ∃ p ∈ upwards W, crossing T p (north p) := by
    obtain ⟨p, hp, q, hq, away, adjacent⟩ := h T sub nonempty neq
    have inW := sub hp
    rcases adjacent with eq | eq | eq | eq
    · exact (horizontal ⟨p, Finset.mem_filter.mpr ⟨inW, eq.symm ▸ hq⟩,
        Or.inl ⟨hp, eq.symm ▸ away⟩⟩).elim
    · exact ⟨p, Finset.mem_filter.mpr ⟨inW, eq.symm ▸ hq⟩, Or.inl ⟨hp, eq.symm ▸ away⟩⟩
    · exact (horizontal ⟨q, Finset.mem_filter.mpr ⟨hq, eq.symm ▸ inW⟩,
        Or.inr ⟨eq.symm ▸ hp, away⟩⟩).elim
    · exact ⟨q, Finset.mem_filter.mpr ⟨hq, eq.symm ▸ inW⟩, Or.inr ⟨eq.symm ▸ hp, away⟩⟩
  let V := (upwards W).filter fun p => crossing T p (north p)
  have any : V.Nonempty := by
    obtain ⟨p, hp, split⟩ := vertical
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, split⟩⟩
  obtain ⟨p, hp, leftmost⟩ := Finset.exists_min_image V Prod.fst any
  obtain ⟨up, split⟩ := Finset.mem_filter.mp hp
  refine ⟨.inr p, Finset.inr_mem_disjSum.mpr (Finset.mem_sdiff.mpr ⟨up, ?_⟩), split⟩
  rintro erased
  obtain ⟨q, hq, eastEq⟩ := Finset.mem_image.mp erased
  obtain ⟨qW, eastW, northW, cornerW⟩ := Finset.mem_filter.mp hq
  have bottom : q ∈ across W := Finset.mem_filter.mpr ⟨qW, eastW⟩
  have top : north q ∈ across W := Finset.mem_filter.mpr ⟨northW, cornerW⟩
  have sameBottom : q ∈ T ↔ east q ∈ T := by
    have no := fun e => horizontal ⟨q, bottom, e⟩
    unfold crossing at no
    tauto
  have sameTop : north q ∈ T ↔ east (north q) ∈ T := by
    have no := fun e => horizontal ⟨north q, top, e⟩
    unfold crossing at no
    tauto
  have commute : north (east q) = east (north q) := rfl
  rw [← eastEq, commute] at split
  have leftSplit : crossing T q (north q) := by
    unfold crossing at split ⊢
    rwa [sameBottom, sameTop]
  have qMem : q ∈ V := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨qW, northW⟩, leftSplit⟩
  have le := leftmost q qMem
  have step : q.1 + 1 = p.1 := congrArg Prod.fst eastEq
  omega

/-- Each filled square pays for its right vertical edge. After deleting
these distinct edges the retained crossing edges still connect the cells. -/
theorem cell_euler (W : Finset Site) (h : linked W) :
    W.card + (filled W).card ≤ (across W).card + (upwards W).card + 1 := by
  classical
  let E := (across W).disjSum (retained W)
  have ends (e : Site ⊕ Site) (he : e ∈ E) :
      (edgeEnds e).1 ∈ W ∧ (edgeEnds e).2 ∈ W := by
    rcases e with p | p
    · exact Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp he)
    · exact Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.inr_mem_disjSum.mp he)).1
  have connected : W.card ≤ E.card + 1 :=
    crossing_card W E edgeEnds ends (fun T sub nonempty neq => retained_crossing h sub nonempty neq)
  have east_injective : Function.Injective east := by
    intro a b eq
    apply Prod.ext
    · have x : a.1 + 1 = b.1 + 1 := congrArg Prod.fst eq
      omega
    · have y : (east a).2 = (east b).2 := congrArg Prod.snd eq
      exact y
  have erasedSub : (filled W).image east ⊆ upwards W := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, eastW, _, cornerW⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨eastW, cornerW⟩
  have erasedCard : ((filled W).image east).card = (filled W).card :=
    Finset.card_image_of_injective _ east_injective
  have split : (retained W).card + (filled W).card = (upwards W).card := by
    rw [← erasedCard]
    exact Finset.card_sdiff_add_card_eq_card erasedSub
  change W.card ≤ ((across W).disjSum (retained W)).card + 1 at connected
  rw [Finset.card_disjSum] at connected
  omega

end Lax610153Proofs
