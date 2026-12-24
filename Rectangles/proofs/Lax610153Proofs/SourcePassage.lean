import Lax610153.Detours
import Lax610153Proofs.RunPassage

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.Shells Lax610153.PreparedShells
open Lax610153.LinkChains Lax610153.GridNetwork Lax610153.Guides
open Lax610153.DiskCuts Lax610153.Shortcuts Lax610153.Detours
open scoped Classical

private theorem lower_end {a p q : ℝ} (hp : a ≤ p) (hq : a ≤ q)
    (atEnd : a ∈ Set.uIcc p q) : a = p ∨ a = q := by
  rcases Set.mem_uIcc.mp atEnd with h | h
  · exact Or.inl (le_antisymm hp h.1)
  · exact Or.inr (le_antisymm hq h.1)

private theorem upper_end {a p q : ℝ} (hp : p ≤ a) (hq : q ≤ a)
    (atEnd : a ∈ Set.uIcc p q) : a = p ∨ a = q := by
  rcases Set.mem_uIcc.mp atEnd with h | h
  · exact Or.inr (le_antisymm h.2 hq)
  · exact Or.inl (le_antisymm h.2 hp)

private theorem scalar_sublink_end {a b p q z : ℝ}
    (hp : p ∈ Set.uIcc a b) (hq : q ∈ Set.uIcc a b) (hz : z ∈ Set.uIcc p q)
    (original : z = a ∨ z = b) : z = p ∨ z = q := by
  rcases le_total a b with forward | backward
  · rw [Set.uIcc_of_le forward] at hp hq
    rcases original with rfl | rfl
    · exact lower_end hp.1 hq.1 hz
    · exact upper_end hp.2 hq.2 hz
  · rw [Set.uIcc_of_ge backward] at hp hq
    rcases original with rfl | rfl
    · exact upper_end hp.2 hq.2 hz
    · exact lower_end hp.1 hq.1 hz

private theorem projections {a b z : Point} (hz : z ∈ Set.uIcc a b) :
    z.1 ∈ Set.uIcc a.1 b.1 ∧ z.2 ∈ Set.uIcc a.2 b.2 := by
  rwa [Set.uIcc_prod_eq] at hz

private theorem sublink_aligned_end {a b p q : Point} (axis : aligned a b)
    (sub : Set.uIcc p q ⊆ Set.uIcc a b) :
    aligned p q ∧ ∀ z ∈ Set.uIcc p q, z = a ∨ z = b → z = p ∨ z = q := by
  have hp := projections (sub Set.left_mem_uIcc)
  have hq := projections (sub Set.right_mem_uIcc)
  rcases axis with upright | flat
  · have xEq {z : Point} (hz : z ∈ Set.uIcc a b) : z.1 = a.1 := by
      have left := (projections hz).1
      rwa [← upright,Set.uIcc_self,Set.mem_singleton_iff] at left
    have px := xEq (sub Set.left_mem_uIcc)
    have qx := xEq (sub Set.right_mem_uIcc)
    refine ⟨Or.inl (px.trans qx.symm),?_⟩
    intro z hz original
    have zx := xEq (sub hz)
    have zy := scalar_sublink_end hp.2 hq.2 (projections hz).2
      (original.imp (congrArg Prod.snd) (congrArg Prod.snd))
    exact zy.imp (Prod.ext (zx.trans px.symm)) (Prod.ext (zx.trans qx.symm))
  · have yEq {z : Point} (hz : z ∈ Set.uIcc a b) : z.2 = a.2 := by
      have right := (projections hz).2
      rwa [← flat,Set.uIcc_self,Set.mem_singleton_iff] at right
    have py := yEq (sub Set.left_mem_uIcc)
    have qy := yEq (sub Set.right_mem_uIcc)
    refine ⟨Or.inr (py.trans qy.symm),?_⟩
    intro z hz original
    have zy := yEq (sub hz)
    have zx := scalar_sublink_end hp.1 hq.1 (projections hz).1
      (original.imp (congrArg Prod.fst) (congrArg Prod.fst))
    exact zx.imp (fun eq => Prod.ext eq (zy.trans py.symm))
      (fun eq => Prod.ext eq (zy.trans qy.symm))

/-- A retained straight portion of the bounded walk is a passage
through precisely the fresh shells that miss both of its endpoints. -/
theorem source_passage {n : ℕ} {R : Fin n → Box ℕ} {V : Family n}
    {F P : Region} {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) (b : Fin n → Bool)
    (T : Family n) {l : ℕ} {x : ℕ → Point}
    (path : boundedWalk (fun i => central (Q i) (h.size i) (b i)) T P (marked P V Q) l x)
    (start : x 0 ∈ marked P V Q) (finish : x l ∈ marked P V Q)
    {p q : Point} (link : sourceLink l x p q) (ends : tight (fresh V Q P) Q p q) :
    aligned p q ∧ Set.uIcc p q ⊆ P ∧
      (∀ z ∈ Set.uIcc p q, z ∈ marked P V Q → (z = x 0 ∨ z = x l) ∧ (z = p ∨ z = q)) ∧
      through V Q p q ⊆ fresh V Q P ∧
      ((through V Q p q).Nonempty → ∃ s, Passage h b T (through V Q p q) s) := by
  obtain ⟨i,hi,sub⟩ := link
  have geo := path.1 i hi
  have short := path.2.1 i hi
  have ⟨axis,edgeEnd⟩ := sublink_aligned_end geo.1 sub
  have room := sub.trans geo.2
  have original_end {z : Point} (hz : z ∈ Set.uIcc (x i) (x (i+1)))
      (fixed : z ∈ marked P V Q) : z = x i ∨ z = x (i+1) := by
    by_contra! ne
    exact Set.disjoint_left.mp short.2 ⟨hz,by simp [ne.1,ne.2]⟩ fixed
  have markIff (z : Point) (hz : z ∈ Set.uIcc (x i) (x (i+1))) :
      z ∈ marked P V Q ↔ z = x 0 ∨ z = x l := by
    constructor
    · intro fixed
      have walkEnd (j : ℕ) (hj : j ≤ l) (eq : z = x j) : z = x 0 ∨ z = x l := by
        by_cases first : j = 0
        · exact Or.inl (first ▸ eq)
        by_cases last : j = l
        · exact Or.inr (last ▸ eq)
        exact (path.2.2 j (by omega) (by omega) (eq ▸ fixed)).elim
      exact (original_end hz fixed).elim (walkEnd i hi.le) (walkEnd (i+1) hi)
    · rintro (rfl | rfl)
      · exact start
      · exact finish
  have fixedEnd (z : Point) (hz : z ∈ Set.uIcc p q) (fixed : z ∈ marked P V Q) :
      (z = x 0 ∨ z = x l) ∧ (z = p ∨ z = q) := by
    exact ⟨(markIff z (sub hz)).mp fixed,edgeEnd z hz (original_end (sub hz) fixed)⟩
  have clear : Disjoint (Set.uIcc p q \ {p,q}) (marked P V Q) := by
    apply Set.disjoint_left.mpr
    intro z hz fixed
    exact hz.2 (by simpa using (fixedEnd z hz.1 fixed).2)
  have sparseSub : sparse (fun i => central (Q i) (h.size i) (b i)) T (Set.uIcc p q) := by
    apply le_trans (Finset.card_le_card ?_) short.1
    intro k hk
    obtain ⟨inT,z,hz,rep⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨inT,z,sub hz,rep⟩
  have ne : p ≠ q := fun eq => ends.1 (Or.inl eq)
  exact ⟨axis,room,fixedEnd,run_passage h b T axis ne clear sparseSub⟩

end Lax610153Proofs
