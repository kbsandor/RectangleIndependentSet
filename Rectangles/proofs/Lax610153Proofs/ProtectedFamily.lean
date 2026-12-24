import Lax610153.Detours

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Shells Lax610153.Detours

private theorem through_mem {n : ℕ} {V : Family n} {Q : Fin n → Box ℝ}
    {j : Fin n} {p q : Point} :
    j ∈ through V Q p q ↔
      j ∈ V ∧ (Set.uIcc p q ∩ boxSet (Q j)).Nonempty ∧
        p ∉ boxSet (Q j) ∧ q ∉ boxSet (Q j) := by
  simp [through]

private theorem box_interval_closed {B : Box ℝ} {z w : Point}
    (hz : z ∈ boxSet B) (hw : w ∈ boxSet B) :
    Set.uIcc z w ⊆ boxSet B := by
  intro k hk
  rw [Set.uIcc_prod_eq] at hk
  exact ⟨Set.uIcc_subset_Icc hz.1 hw.1 hk.1, Set.uIcc_subset_Icc hz.2 hw.2 hk.2⟩

/-- Removing the selected shell leaves disjoint families of shells met
by the two retained sublinks. -/
theorem split_family {n : ℕ} {R : Fin n → Box ℕ} {V D : Family n} {F : Region}
    {Q : Fin n → Box ℝ} {i : Fin n} {p q u v : Point}
    (h : ShellFamily R V F Q) (sub : D ⊆ through V Q p q) (mem : i ∈ D)
    (a : u ∈ boxSet (Q i)) (b : v ∈ boxSet (Q i))
    (sep : ∀ z ∈ Set.uIcc p u, ∀ w ∈ Set.uIcc v q, Set.uIcc u v ⊆ Set.uIcc z w)
    (cover : ∀ z ∈ Set.uIcc p q,
      z ∈ Set.uIcc p u ∨ z ∈ Set.uIcc v q ∨
        (z ∈ Set.uIcc u v ∧ z ∈ boxSet (Q i))) :
    ∃ L H : Family n, L ⊆ through V Q p u ∧ H ⊆ through V Q v q ∧
      insert i (L ∪ H) = D ∧ i ∉ L ∧ i ∉ H ∧ Disjoint L H ∧
      L.card + H.card + 1 = D.card := by
  let L := D.erase i ∩ through V Q p u
  let H := D.erase i ∩ through V Q v q
  have iV := (through_mem.mp (sub mem)).1
  have separated {j : Fin n} (hj : j ∈ V) (ne : j ≠ i) {z : Point}
      (atI : z ∈ boxSet (Q i)) : z ∉ boxSet (Q j) :=
    fun atJ => Set.disjoint_left.mp (h.separate hj iV ne) atJ atI
  have leftSub : L ⊆ through V Q p u := fun _ hj => (Finset.mem_inter.mp hj).2
  have rightSub : H ⊆ through V Q v q := fun _ hj => (Finset.mem_inter.mp hj).2
  have leftOut : i ∉ L := fun hi => Finset.notMem_erase i D (Finset.mem_inter.mp hi).1
  have rightOut : i ∉ H := fun hi => Finset.notMem_erase i D (Finset.mem_inter.mp hi).1
  have apart : Disjoint L H := by
    refine Finset.disjoint_left.mpr fun j lj rj => ?_
    obtain ⟨_, ⟨z, hz, atZ⟩, _, uOut⟩ := through_mem.mp (leftSub lj)
    obtain ⟨_, ⟨w, hw, atW⟩, _, _⟩ := through_mem.mp (rightSub rj)
    exact uOut (box_interval_closed atZ atW (sep z hz w hw Set.left_mem_uIcc))
  have union : L ∪ H = D.erase i := by
    ext j
    constructor
    · intro hj
      rcases Finset.mem_union.mp hj with hl | hr
      · exact (Finset.mem_inter.mp hl).1
      · exact (Finset.mem_inter.mp hr).1
    · intro hj
      obtain ⟨ne, inD⟩ := Finset.mem_erase.mp hj
      obtain ⟨jV, ⟨z, hz, atJ⟩, pOut, qOut⟩ := through_mem.mp (sub inD)
      rcases cover z hz with left | right | ⟨_, atI⟩
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨hj, through_mem.mpr ⟨jV, ⟨z, left, atJ⟩, pOut, separated jV ne a⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨hj, through_mem.mpr ⟨jV, ⟨z, right, atJ⟩, separated jV ne b, qOut⟩⟩)
      · exact (separated jV ne atI atJ).elim
  have recover : insert i (L ∪ H) = D := by
    rw [union, Finset.insert_erase mem]
  have out : i ∉ L ∪ H := fun hi => (Finset.mem_union.mp hi).elim leftOut rightOut
  refine ⟨L, H, leftSub, rightSub, recover, leftOut, rightOut, apart, ?_⟩
  rw [← Finset.card_union_of_disjoint apart, ← Finset.card_insert_of_notMem out, recover]

/-- The two retained sublinks can meet only at coinciding shell
endpoints. -/
theorem split_link_only {B : Box ℝ} {p q u v : Point}
    (a : u ∈ boxSet B) (b : v ∈ boxSet B)
    (left : ∀ z ∈ Set.uIcc p u, z ∈ boxSet B → z = u)
    (right : ∀ z ∈ Set.uIcc v q, z ∈ boxSet B → z = v)
    (sep : ∀ z ∈ Set.uIcc p u, ∀ w ∈ Set.uIcc v q, Set.uIcc u v ⊆ Set.uIcc z w) :
    ∀ z ∈ Set.uIcc p u, z ∈ Set.uIcc v q → z = u ∧ z = v := by
  intro z hz hw
  have uAt : u ∈ Set.uIcc z z := sep z hz z hw Set.left_mem_uIcc
  have vAt : v ∈ Set.uIcc z z := sep z hz z hw Set.right_mem_uIcc
  have uEq : u = z := by simpa using uAt
  have vEq : v = z := by simpa using vAt
  exact ⟨left z hz (uEq ▸ a), right z hw (vEq ▸ b)⟩

end Lax610153Proofs
