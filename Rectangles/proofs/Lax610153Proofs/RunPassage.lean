import Lax610153.Shortcuts
import Lax610153Proofs.ClosedPassage

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.Extensions Lax610153.Shells Lax610153.PreparedShells
open Lax610153.LinkChains Lax610153.GridNetwork Lax610153.Guides Lax610153.DiskCuts
open scoped Classical

private theorem run_as_segment {p q : Point} (axis : aligned p q) (ne : p ≠ q) :
    ∃ s : Segment, points s = Set.uIcc p q ∧
      ((along s s.lo = p ∧ along s s.hi = q) ∨ (along s s.lo = q ∧ along s s.hi = p)) := by
  rcases axis with sameX | sameY
  · have diff : p.2 ≠ q.2 := fun eq => ne (Prod.ext sameX eq)
    let s : Segment := ⟨true, min p.2 q.2, max p.2 q.2, p.1,min_lt_max.mpr diff⟩
    refine ⟨s,?_,?_⟩
    · rw [Set.uIcc_prod_eq]
      change {p.1} ×ˢ Set.Icc (min p.2 q.2) (max p.2 q.2) = _
      rw [← sameX,Set.uIcc_self]
      rfl
    · rcases le_total p.2 q.2 with le | le
      · left
        exact ⟨Prod.ext rfl (min_eq_left le),Prod.ext sameX (max_eq_right le)⟩
      · right
        exact ⟨Prod.ext sameX (min_eq_right le),Prod.ext rfl (max_eq_left le)⟩
  · have diff : p.1 ≠ q.1 := fun eq => ne (Prod.ext eq sameY)
    let s : Segment := ⟨false, min p.1 q.1, max p.1 q.1, p.2,min_lt_max.mpr diff⟩
    refine ⟨s,?_,?_⟩
    · rw [Set.uIcc_prod_eq]
      change Set.Icc (min p.1 q.1) (max p.1 q.1) ×ˢ {p.2} = _
      rw [← sameY,Set.uIcc_self]
      rfl
    · rcases le_total p.1 q.1 with le | le
      · left
        exact ⟨Prod.ext (min_eq_left le) rfl,Prod.ext (max_eq_right le) sameY⟩
      · right
        exact ⟨Prod.ext (min_eq_right le) sameY,Prod.ext (max_eq_left le) rfl⟩

private theorem interval_in_box {Q : Box ℝ} {p q : Point}
    (hp : p ∈ boxSet Q) (hq : q ∈ boxSet Q) : Set.uIcc p q ⊆ boxSet Q := by
  rw [Set.uIcc_prod_eq]
  exact fun _ hx => ⟨Set.uIcc_subset_Icc hp.1 hq.1 hx.1,Set.uIcc_subset_Icc hp.2 hq.2 hx.2⟩

/-- A straight run can pass only through fresh shells apart from its
endpoint shells. If it meets any such shell, a trimmed subsegment
certifies the passage through precisely those shells. -/
theorem run_passage {n : ℕ} {R : Fin n → Box ℕ} {V : Family n} {F P : Region}
    {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) (b : Fin n → Bool) (T : Family n)
    {p q : Point} (axis : aligned p q) (ne : p ≠ q)
    (safe : Disjoint (Set.uIcc p q \ {p,q}) (marked P V Q))
    (hits : sparse (fun i => central (Q i) (h.size i) (b i)) T (Set.uIcc p q)) :
    let A := V.filter fun i => (Set.uIcc p q ∩ boxSet (Q i)).Nonempty ∧
      p ∉ boxSet (Q i) ∧ q ∉ boxSet (Q i)
    A ⊆ fresh V Q P ∧ (A.Nonempty → ∃ s, Passage h b T A s) := by
  intro A
  refine ⟨?_,?_⟩
  · intro i hi
    obtain ⟨inV,⟨z,hz,zi⟩,noP,noQ⟩ := Finset.mem_filter.mp hi
    by_contra old
    have zp : z ≠ p := fun eq => noP (eq ▸ zi)
    have zq : z ≠ q := fun eq => noQ (eq ▸ zi)
    have middle : z ∈ Set.uIcc p q \ {p,q} := ⟨hz,by simp [zp,zq]⟩
    have fixed : z ∈ marked P V Q :=
      Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_sdiff.mpr ⟨inV,old⟩,zi⟩)
    exact Set.disjoint_left.mp safe middle fixed
  intro neA
  obtain ⟨j,hj⟩ := neA
  obtain ⟨jV,⟨z,here,onJ⟩,jClear,_⟩ := Finset.mem_filter.mp hj
  obtain ⟨s,shape,ends⟩ := run_as_segment axis ne
  have different (i : Fin n) (hi : i ∈ V) :
      along s s.lo ∈ boxSet (Q i) → along s s.hi ∉ boxSet (Q i) := by
    intro atLo atHi
    have atP : p ∈ boxSet (Q i) := by
      rcases ends with ⟨a,_⟩ | ⟨_,a⟩
      · exact a ▸ atLo
      · exact a ▸ atHi
    have atQ : q ∈ boxSet (Q i) := by
      rcases ends with ⟨_,a⟩ | ⟨a,_⟩
      · exact a ▸ atHi
      · exact a ▸ atLo
    have onI := interval_in_box atP atQ here
    have same : i = j := by
      by_contra distinct
      exact Set.disjoint_left.mp (h.separate hi jV distinct) onI onJ
    exact jClear (same ▸ atP)
  have sparseS : (T.filter fun i =>
      (points s ∩ points (central (Q i) (h.size i) (b i))).Nonempty).card ≤ 1 := by
    rw [shape]
    exact hits
  obtain ⟨t,_,_,_,passage⟩ := passage_after_trimming h b T s different sparseS
  have eq : (V.filter fun i => (points s ∩ boxSet (Q i)).Nonempty ∧
      along s s.lo ∉ boxSet (Q i) ∧ along s s.hi ∉ boxSet (Q i)) = A := by
    dsimp only [A]
    rw [shape]
    rcases ends with ⟨start,stop⟩ | ⟨start,stop⟩
    · rw [start,stop]
    · rw [start,stop]
      ext i
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => and_congr_right fun _ => and_comm
  exact ⟨t,eq ▸ passage⟩

end Lax610153Proofs
