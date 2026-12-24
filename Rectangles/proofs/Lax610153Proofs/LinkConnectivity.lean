import Lax610153.LinkGraph

namespace Lax610153Proofs
open Lax610153.LinkGraph SimpleGraph
open scoped Classical

/-- If every predicate constant along the occupied links is constant
on the occupied vertices, the occupied induced graph is preconnected. -/
theorem link_connected {α β : Type} (W : Finset α) (L : Finset β) (f g : β → α)
    (valid : ∀ e ∈ L, f e ∈ W ∧ g e ∈ W) (occ : α → Prop)
    (cut : ∀ c : α → Prop,
      (∀ e ∈ L, occ (f e) → occ (g e) → (c (f e) ↔ c (g e))) →
      ∀ x ∈ W, occ x → ∀ y ∈ W, occ y → (c x ↔ c y)) :
    ((linkGraph W L f g).induce {x | occ x.val}).Preconnected := by
  let X : Set ↥W := {x | occ x.val}
  let G := (linkGraph W L f g).induce X
  change G.Preconnected
  intro x y
  let color (p : α) := ∃ z : ↥X, z.val.val = p ∧ G.Reachable x z
  have read (v : ↥X) : color v.val.val ↔ G.Reachable x v := by
    constructor
    · rintro ⟨z,eq,h⟩
      have same : z = v := Subtype.ext (Subtype.ext eq)
      exact same ▸ h
    · exact fun h => ⟨v,rfl,h⟩
  have constant (e : β) (he : e ∈ L) (hf : occ (f e)) (hg : occ (g e)) :
      color (f e) ↔ color (g e) := by
    by_cases same : f e = g e
    · rw [same]
    let a : ↥X := ⟨⟨f e,(valid e he).1⟩,hf⟩
    let b : ↥X := ⟨⟨g e,(valid e he).2⟩,hg⟩
    have diff : a.val ≠ b.val := fun eq => same (congrArg Subtype.val eq)
    have edge : G.Adj a b := ⟨diff,e,he,Or.inl ⟨rfl,rfl⟩⟩
    exact (read a).trans
      ((show G.Reachable x a ↔ G.Reachable x b from
        ⟨fun h => h.trans edge.reachable, fun h => h.trans edge.symm.reachable⟩).trans (read b).symm)
  have agree := cut color constant x.val.val x.val.property x.property y.val.val y.val.property y.property
  exact (read y).mp (agree.mp ((read x).mpr Reachable.rfl))

private theorem link_card {α β : Type} (W : Finset α) (L : Finset β) (f g : β → α)
    (valid : ∀ e ∈ L, f e ∈ W ∧ g e ∈ W) :
    Nat.card (linkGraph W L f g).edgeSet ≤ L.card := by
  let G := linkGraph W L f g
  let : Fintype G.edgeSet := Fintype.ofFinite _
  let toEdge (e : ↥L) : Sym2 ↥W :=
    s((⟨f e.val,(valid e.val e.property).1⟩ : ↥W),(⟨g e.val,(valid e.val e.property).2⟩ : ↥W))
  have sub : G.edgeFinset ⊆ L.attach.image toEdge := by
    intro a ha
    induction a using Sym2.inductionOn with
    | hf x y =>
      have adj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp ha
      obtain ⟨_,e,he,h⟩ := adj
      refine Finset.mem_image.mpr ⟨⟨e,he⟩,Finset.mem_attach _ _,?_⟩
      let p : ↥W := ⟨f e,(valid e he).1⟩
      let q : ↥W := ⟨g e,(valid e he).2⟩
      change s(p,q) = s(x,y)
      rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [show p = x from Subtype.ext h₁, show q = y from Subtype.ext h₂]
      · rw [show p = y from Subtype.ext h₁, show q = x from Subtype.ext h₂, Sym2.eq_swap]
  change Nat.card G.edgeSet ≤ L.card
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq Finset.card_attach)

/-- A nonempty connected link graph with at most one fewer links than
vertices is a tree, even if the link list was allowed to repeat edges. -/
theorem link_tree {α β : Type} (W : Finset α) (L : Finset β) (f g : β → α)
    (valid : ∀ e ∈ L, f e ∈ W ∧ g e ∈ W)
    (ne : W.Nonempty) (cards : L.card + 1 ≤ W.card)
    (cut : ∀ c : α → Prop, (∀ e ∈ L, c (f e) ↔ c (g e)) →
      ∀ x ∈ W, ∀ y ∈ W, c x ↔ c y) :
    (linkGraph W L f g).IsTree := by
  let G := linkGraph W L f g
  let X : Set ↥W := {x | (fun _ : α => True) x.val}
  have pre : (G.induce X).Preconnected :=
    link_connected W L f g valid (fun _ => True)
      (fun c h x hx _ y hy _ => cut c (fun e he => h e he trivial trivial) x hx y hy)
  let forget : G.induce X →g G :=
    ⟨Subtype.val, fun edge => edge⟩
  obtain ⟨r,hr⟩ := ne
  have connected : G.Connected := by
    rw [connected_iff]
    exact ⟨pre.map forget (fun v => ⟨⟨v,trivial⟩,rfl⟩), ⟨⟨r,hr⟩⟩⟩
  have lower := connected.card_vert_le_card_edgeSet_add_one
  have upper : Nat.card G.edgeSet + 1 ≤ Nat.card ↥W := by
    rw [Nat.card_eq_finsetCard]
    exact (Nat.add_le_add_right (link_card W L f g valid) 1).trans cards
  exact isTree_iff_connected_and_card.mpr ⟨connected, le_antisymm upper lower⟩

end Lax610153Proofs
