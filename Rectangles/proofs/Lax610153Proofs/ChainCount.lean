import Lax610153.Groups
import Lax610153Proofs.MixedResults

namespace Lax610153Proofs
open Lax610153.Groups

variable {α β : Type} {G : Set α} {A : α → α → Prop}

theorem chain_self {x : α} (h : x ∈ G) : x ∈ chain G A x :=
  ⟨h, .refl⟩

theorem chain_closed {C : Set α} (h : C ∈ chains G A) {x y : α}
    (hx : x ∈ C) (hy : y ∈ G) (a : A x y) : y ∈ C := by
  obtain ⟨z, _, rfl⟩ := h
  exact ⟨hy, hx.2.tail ⟨hx.1, hy, a⟩⟩

theorem chain_partition (s : ∀ ⦃x y⦄, A x y → A y x) :
    ⋃₀ chains G A = G ∧ (chains G A).PairwiseDisjoint id := by
  let : Std.Symm (fun x y => x ∈ G ∧ y ∈ G ∧ A x y) :=
    ⟨fun _ _ h => ⟨h.2.1, h.1, s h.2.2⟩⟩
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨_, ⟨y, _, rfl⟩, h⟩ := Set.mem_sUnion.mp hx
      exact h.1
    · intro h
      exact Set.mem_sUnion.mpr ⟨chain G A x, ⟨x, h, rfl⟩, chain_self h⟩
  · intro C hc D hd ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply ne
    obtain ⟨u, _, rfl⟩ := hc
    obtain ⟨v, _, rfl⟩ := hd
    have huv := hx.2.trans (symm hy.2)
    ext y
    exact ⟨fun h => ⟨h.1, (symm huv).trans h.2⟩, fun h => ⟨h.1, huv.trans h.2⟩⟩

theorem chains_bound (s : ∀ ⦃x y⦄, A x y → A y x) {K : Set β}
    (fk : K.Finite) (f : β → α) (exit : ∀ C ∈ chains G A, ∃ i ∈ K, f i ∈ C) :
    (chains G A).ncard ≤ K.ncard := by
  classical
  let : Finite K := Set.finite_coe_iff.mpr fk
  have existsExit (C : chains G A) : ∃ k : K, f k ∈ C.val := by
    obtain ⟨i, hi, hfi⟩ := exit C.val C.property
    exact ⟨⟨i, hi⟩, hfi⟩
  let chooseExit (C : chains G A) : K := (existsExit C).choose
  have chosen (C : chains G A) : f (chooseExit C) ∈ C.val :=
    (existsExit C).choose_spec
  have injective : Function.Injective chooseExit := by
    intro C D eq
    apply Subtype.ext
    by_contra ne
    have disjoint := (chain_partition s).2 C.property D.property ne
    exact Set.disjoint_left.mp disjoint (chosen C) (eq ▸ chosen D)
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective chooseExit injective

theorem chain_constant {C : Set α} (hc : C ∈ chains G A) (f : α → β)
    (keep : ∀ x ∈ G, ∀ y ∈ G, A x y → f x = f y) :
    ∀ x ∈ C, ∀ y ∈ C, f x = f y := by
  obtain ⟨z, _, rfl⟩ := hc
  have preserved {x : α} (h : x ∈ chain G A z) : f z = f x := by
    have path := h.2
    clear h
    induction path with
    | refl => rfl
    | @tail u v _ step ih => exact ih.trans (keep u step.1 v step.2.1 step.2.2)
  exact fun _ hx _ hy => (preserved hx).symm.trans (preserved hy)

end Lax610153Proofs
