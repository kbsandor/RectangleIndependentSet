import Lax610153.Detours
import Lax610153.Shells

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Shells Lax610153.Detours
open scoped Classical

private theorem box_frontier_subset (Q : Box ℝ) : frontier (boxSet Q) ⊆ boxSet Q := by
  intro z hz
  have closed : IsClosed (boxSet Q) := isClosed_Icc.prod isClosed_Icc
  rw [← closed.closure_eq]
  exact hz.1

private theorem box_contains_link {Q : Box ℝ} {z w : Point}
    (hz : z ∈ boxSet Q) (hw : w ∈ boxSet Q) : Set.uIcc z w ⊆ boxSet Q := by
  rw [Set.uIcc_prod_eq]
  exact fun _ h => ⟨Set.uIcc_subset_Icc hz.1 hw.1 h.1,Set.uIcc_subset_Icc hz.2 hw.2 h.2⟩

/-- Replacing a crossed shell interval by a perimeter portion combines
the protected left and right passages. No other shell can meet both
straight portions, since it would contain a contact on the crossed shell. -/
theorem protect_union {n : ℕ} {R : Fin n → Box ℕ} {V D L H : Family n}
    {F K J M : Region} {Q : Fin n → Box ℝ} {i : Fin n} {p q u v : Point}
    (h : ShellFamily R V F Q) (sub : D ⊆ through V Q p q)
    (li : i ∉ L) (ri : i ∉ H) (eq : insert i (L ∪ H) = D)
    (ls : L ⊆ through V Q p u) (rs : H ⊆ through V Q v q)
    (uv : u ∈ frontier (boxSet (Q i))) (vv : v ∈ frontier (boxSet (Q i)))
    (s : Set.uIcc p u ⊆ Set.uIcc p q) (t : Set.uIcc v q ⊆ Set.uIcc p q)
    (left : ∀ z ∈ Set.uIcc p u, z ∈ boxSet (Q i) → z = u)
    (right : ∀ z ∈ Set.uIcc v q, z ∈ boxSet (Q i) → z = v)
    (sep : ∀ z ∈ Set.uIcc p u, ∀ w ∈ Set.uIcc v q, Set.uIcc u v ⊆ Set.uIcc z w)
    (cover : ∀ z ∈ Set.uIcc p q, z ∈ Set.uIcc p u ∨ z ∈ Set.uIcc v q ∨ z ∈ interior (boxSet (Q i)))
    (mk : M ⊆ frontier (boxSet (Q i)))
    (l : protects L Q p u K) (r : protects H Q v q J) :
    protects D Q p q (K ∪ M ∪ J) := by
  have liD : L ⊆ D := fun _ ha => eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ ha)
  have riD : H ⊆ D := fun _ ha => eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ ha)
  have iD : i ∈ D := eq ▸ Finset.mem_insert_self _ _
  have memV {a : Fin n} (ha : a ∈ D) : a ∈ V := (Finset.mem_filter.mp (sub ha)).1
  have avoids_perimeter {a b : Fin n} (ha : a ∈ D) (hb : b ∈ D)
      {z : Point} (atB : z ∈ frontier (boxSet (Q b))) : z ∉ interior (boxSet (Q a)) := by
    by_cases same : a = b
    · exact same.symm ▸ atB.2
    · intro inside
      exact Set.disjoint_left.mp (h.separate (memV ha) (memV hb) same)
        (interior_subset inside) (box_frontier_subset _ atB)
  have notBoth {a : Fin n} (ha : a ∈ D) (ne : a ≠ i)
      {z w : Point} (hz : z ∈ Set.uIcc p u) (hw : w ∈ Set.uIcc v q)
      (za : z ∈ boxSet (Q a)) (wa : w ∈ boxSet (Q a)) : False := by
    have ua := box_contains_link za wa (sep z hz w hw Set.left_mem_uIcc)
    exact Set.disjoint_left.mp (h.separate (memV ha) (memV iD) ne) ua (box_frontier_subset _ uv)
  have avoidK {a : Fin n} (ha : a ∈ D) {z : Point} (hz : z ∈ K) :
      z ∉ interior (boxSet (Q a)) := by
    by_cases inL : a ∈ L
    · exact Set.disjoint_left.mp (l.2.1 a inL) hz
    rcases l.1 hz with on | onPerimeter
    · intro inside
      have announced : a = i ∨ a ∈ H :=
        (Finset.mem_insert.mp (eq.symm ▸ ha)).imp_right
          (fun hUnion => (Finset.mem_union.mp hUnion).resolve_left inL)
      rcases announced with rfl | inH
      · have same := left z on (interior_subset inside)
        exact uv.2 (same ▸ inside)
      · obtain ⟨w,hw,wa⟩ := (Finset.mem_filter.mp (rs inH)).2.1
        exact notBoth ha (fun same => ri (same ▸ inH)) on hw (interior_subset inside) wa
    · obtain ⟨b,hb,atB⟩ := Set.mem_iUnion₂.mp onPerimeter
      exact avoids_perimeter ha (liD hb) atB
  have avoidJ {a : Fin n} (ha : a ∈ D) {z : Point} (hz : z ∈ J) :
      z ∉ interior (boxSet (Q a)) := by
    by_cases inH : a ∈ H
    · exact Set.disjoint_left.mp (r.2.1 a inH) hz
    rcases r.1 hz with on | onPerimeter
    · intro inside
      have announced : a = i ∨ a ∈ L :=
        (Finset.mem_insert.mp (eq.symm ▸ ha)).imp_right
          (fun hUnion => (Finset.mem_union.mp hUnion).resolve_right inH)
      rcases announced with rfl | inL
      · have same := right z on (interior_subset inside)
        exact vv.2 (same ▸ inside)
      · obtain ⟨w,hw,wa⟩ := (Finset.mem_filter.mp (ls inL)).2.1
        exact notBoth ha (fun same => li (same ▸ inL)) hw on wa (interior_subset inside)
    · obtain ⟨b,hb,atB⟩ := Set.mem_iUnion₂.mp onPerimeter
      exact avoids_perimeter ha (riD hb) atB
  refine ⟨?_,?_,?_⟩
  · rintro z ((hz | hz) | hz)
    · rcases l.1 hz with on | perimeter
      · exact Or.inl (s on)
      · obtain ⟨b,hb,atB⟩ := Set.mem_iUnion₂.mp perimeter
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨b,liD hb,atB⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,iD,mk hz⟩)
    · rcases r.1 hz with on | perimeter
      · exact Or.inl (t on)
      · obtain ⟨b,hb,atB⟩ := Set.mem_iUnion₂.mp perimeter
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨b,riD hb,atB⟩)
  · intro a ha
    apply Set.disjoint_left.mpr
    rintro z ((hz | hz) | hz)
    · exact avoidK ha hz
    · exact avoids_perimeter ha iD (mk hz)
    · exact avoidJ ha hz
  · intro z hz outside
    rcases cover z hz with inL | inH | inner
    · exact Or.inl (Or.inl (l.2.2 z inL (fun a ha => outside a (liD ha))))
    · exact Or.inr (r.2.2 z inH (fun a ha => outside a (riD ha)))
    · exact (outside i iD inner).elim

end Lax610153Proofs
