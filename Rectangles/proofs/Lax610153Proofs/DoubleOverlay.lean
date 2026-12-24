import Lax610153Proofs.ClosedOverlay

namespace Lax610153Proofs

/-- Count simultaneous overlaps with two keys by applying the closed
interval overlay to the initial overlaps and then to their intersections. -/
theorem double_closed {α β κ : Type} {A : Set α} {B : Set β} (ha : A.Finite) (hb : B.Finite)
    (U : α → Set ℝ) (V : β → Set ℝ) (f g : α → κ) (h : β → κ)
    (u : ∀ i ∈ A, ∃ l r, l ≤ r ∧ U i = Set.Icc l r)
    (v : ∀ i ∈ B, ∃ l r, l ≤ r ∧ V i = Set.Icc l r)
    (df : ∀ i j, i ∈ A → j ∈ A → f i = f j → i ≠ j → Disjoint (U i) (U j))
    (dg : ∀ i j, i ∈ A → j ∈ A → g i = g j → i ≠ j → Disjoint (U i) (U j))
    (dh : ∀ i j, i ∈ B → j ∈ B → h i = h j → i ≠ j → Disjoint (V i) (V j)) :
    {z : (α × β) × β | z.1.1 ∈ A ∧ z.1.2 ∈ B ∧ z.2 ∈ B ∧ f z.1.1 = h z.1.2 ∧
      g z.1.1 = h z.2 ∧ ((U z.1.1 ∩ V z.1.2) ∩ V z.2).Nonempty}.ncard ≤
        A.ncard + 2 * B.ncard := by
  let C : Set (α × β) :=
    {z | z.1 ∈ A ∧ z.2 ∈ B ∧ f z.1 = h z.2 ∧ (U z.1 ∩ V z.2).Nonempty}
  let W (z : α × β) := U z.1 ∩ V z.2
  have hc : C.Finite := (ha.prod hb).subset fun _ hz => ⟨hz.1, hz.2.1⟩
  have count : C.ncard ≤ A.ncard + B.ncard := keyed_closed ha hb U V f h u v df dh
  have intervals (z : α × β) (hz : z ∈ C) : ∃ l r, l ≤ r ∧ W z = Set.Icc l r := by
    obtain ⟨l, r, _, eqU⟩ := u z.1 hz.1
    obtain ⟨l', r', _, eqV⟩ := v z.2 hz.2.1
    have eq : W z = Set.Icc (l ⊔ l') (r ⊓ r') := by
      change U z.1 ∩ V z.2 = _
      rw [eqU, eqV, Set.Icc_inter_Icc]
    have nonempty : (W z).Nonempty := hz.2.2.2
    rw [eq] at nonempty
    exact ⟨l ⊔ l', r ⊓ r', Set.nonempty_Icc.mp nonempty, eq⟩
  have apart (p q : α × β) (hp : p ∈ C) (hq : q ∈ C)
      (same : g p.1 = g q.1) (ne : p ≠ q) : Disjoint (W p) (W q) := by
    by_cases first : p.1 = q.1
    · have second : p.2 ≠ q.2 := fun eq => ne (Prod.ext first eq)
      have key : h p.2 = h q.2 := hp.2.2.1.symm.trans
        ((congrArg f first).trans hq.2.2.1)
      exact (dh p.2 q.2 hp.2.1 hq.2.1 key second).mono Set.inter_subset_right Set.inter_subset_right
    · exact (dg p.1 q.1 hp.1 hq.1 same first).mono Set.inter_subset_left Set.inter_subset_left
  let T : Set ((α × β) × β) :=
    {z | z.1 ∈ C ∧ z.2 ∈ B ∧ g z.1.1 = h z.2 ∧ (W z.1 ∩ V z.2).Nonempty}
  have same : T =
      {z : (α × β) × β | z.1.1 ∈ A ∧ z.1.2 ∈ B ∧ z.2 ∈ B ∧ f z.1.1 = h z.1.2 ∧
        g z.1.1 = h z.2 ∧ ((U z.1.1 ∩ V z.1.2) ∩ V z.2).Nonempty} := by
    ext z
    constructor
    · rintro ⟨⟨za, zb, first, _⟩, zc, second, hit⟩
      exact ⟨za, zb, zc, first, second, hit⟩
    · rintro ⟨za, zb, zc, first, second, hit⟩
      exact ⟨⟨za, zb, first, hit.mono Set.inter_subset_left⟩, zc, second, hit⟩
  have total : T.ncard ≤ C.ncard + B.ncard :=
    keyed_closed hc hb W V (fun z => g z.1) h intervals v apart dh
  rw [← same]
  exact total.trans (by omega)

end Lax610153Proofs
