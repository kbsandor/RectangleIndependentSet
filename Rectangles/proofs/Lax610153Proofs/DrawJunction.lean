import Lax610153.Drawing
import Lax610153Proofs.ArcBasics
import Lax610153Proofs.ShortcutEnds

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Shells Lax610153.DiskCuts Lax610153.Detours Lax610153.Shortcuts Lax610153.Drawing
open Lax610153.LinkChains

/-- Draw a contracted shell junction on its perimeter using at most
four links. If the two endpoints coincide, use the singleton arc. -/
theorem draw_junction {n : ℕ} {R : Fin n → Box ℕ} {V X : Family n} {F P : Region}
    {Q : Fin n → Box ℝ} {p q : Point}
    (h : ShellFamily R V F Q) (sub : X ⊆ V) (inside : p ∈ P)
    (jump : related (fresh V Q P) Q p q)
    (a : ∀ i ∈ fresh V Q P, p ∉ interior (boxSet (Q i)))
    (b : ∀ i ∈ fresh V Q P, q ∉ interior (boxSet (Q i)))
    (safe : ∀ i ∈ X, p ∉ interior (boxSet (Q i))) :
    ∃ M, arc p q 4 M ∧ M ⊆ P ∧ (∀ z ∈ M, related (fresh V Q P) Q p z) ∧
      ∀ i ∈ X, Disjoint M (interior (boxSet (Q i))) := by
  classical
  rcases jump with rfl | ⟨i,hi,hp,hq⟩
  · have single : arc p p 4 {p} := by
      simpa [Set.uIcc_self] using
        arc_mono (arc_straight (p := p) (q := p) (Or.inl rfl)) (by decide : 1 ≤ 4)
    refine ⟨{p},single,Set.singleton_subset_iff.mpr inside,?_,?_⟩
    · intro z hz
      exact Or.inl (Set.mem_singleton_iff.mp hz).symm
    · intro i hi
      exact Set.disjoint_left.mpr fun z hz inj => safe i hi ((Set.mem_singleton_iff.mp hz) ▸ inj)
  · have iV := (Finset.mem_filter.mp hi).1
    have iInside := (Finset.mem_filter.mp hi).2
    have pOn : p ∈ frontier (boxSet (Q i)) := ⟨subset_closure hp,a i hi⟩
    have qOn : q ∈ frontier (boxSet (Q i)) := ⟨subset_closure hq,b i hi⟩
    obtain ⟨M,perimeter,curve⟩ := arc_perimeter (h.size i) pOn qOn
    have closed : IsClosed (boxSet (Q i)) := isClosed_Icc.prod isClosed_Icc
    have insideBox : M ⊆ boxSet (Q i) := fun z hz => closed.closure_eq ▸ (perimeter hz).1
    refine ⟨M,curve,insideBox.trans (iInside.trans interior_subset),?_,?_⟩
    · exact fun z hz => Or.inr ⟨i,hi,hp,insideBox hz⟩
    · intro j hj
      apply Set.disjoint_left.mpr
      intro z hz inner
      by_cases same : i = j
      · subst j
        exact (perimeter hz).2 inner
      · exact Set.disjoint_left.mp (h.separate iV (sub hj) same) (insideBox hz) (interior_subset inner)

/-- A shell charged on the current straight portion cannot also be
charged on the rest. A shared shell would force its contact on the
current portion to be an endpoint, contrary to being traversed. -/
theorem through_join_disjoint {n : ℕ} {R : Fin n → Box ℕ} {V : Family n} {F P : Region}
    {Q : Fin n → Box ℝ} (_h : ShellFamily R V F Q) {U : Family n} {Z : Region}
    {p q r : Point} (new : through V Q p q ⊆ fresh V Q P)
    (contacts : ∀ i ∈ U, (Z ∩ boxSet (Q i)).Nonempty)
    (only : ∀ z ∈ Set.uIcc p q, ∀ w ∈ Z, related (fresh V Q P) Q z w → z = q ∧ w = r) :
    Disjoint (through V Q p q) U := by
  classical
  apply Finset.disjoint_left.mpr
  intro i throughI restI
  obtain ⟨_,⟨z,zLine,zBox⟩,_,notEnd⟩ := Finset.mem_filter.mp throughI
  obtain ⟨w,wIn,wBox⟩ := contacts i restI
  have shared : related (fresh V Q P) Q z w := Or.inr ⟨i,new throughI,zBox,wBox⟩
  exact notEnd ((only z zLine w wIn shared).1 ▸ zBox)

end Lax610153Proofs
