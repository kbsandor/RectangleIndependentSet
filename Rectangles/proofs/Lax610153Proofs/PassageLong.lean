import Lax610153.PreparedShells
import Lax610153Proofs.ShellPassage
import Lax610153Proofs.ChooseDirections
import Lax610153Proofs.LongRun

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open scoped Classical

open Lax610153.Spines Lax610153.Shells Lax610153.SegmentTrees
open Lax610153.ShellWindows Lax610153.AxisWindows Lax610153.PreparedShells
variable {n : ℕ} {R : Fin n → Box ℕ} {V : Family n} {F : Region} {Q : Fin n → Box ℝ}
variable {h : ShellFamily R V F Q} {w : Fin n → ℚ} {ρ : ℚ} {budget t : ℕ}
variable {k : Fin n → ℤ} {b : Fin n → Bool} {T E U : Family n} {s : Segment}

/-- All members of a bad window enter E. Otherwise each perpendicular
index is either omitted or a genuine hit of an isolated representative. -/
theorem passage_window (p : Prepared h w ρ budget t k b T E)
    (run : Passage h b T U s) (j : ℤ) (W : Family n) (sub : W ⊆ U)
    (size : W.card = t)
    (win : W ∈ perAxis Q (V.filter (fun i => k i = j)) t (!s.vertical)) :
    t ≤ 4 * (W ∩ (E ∪ (T.filter fun i =>
      (points s ∩ points (central (Q i) (h.size i) (b i))).Nonempty))).card := by
  have cross := (shell_passage h s U run.sub run.meet run.span).1
  by_cases small : bad (!s.vertical) b W
  · have all : W ⊆ E := by
      intro i hi
      rw [p.errors]
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      have incl := (axis_size _ _ _ _ _ win).1
      refine ⟨j,Finset.mem_image.mpr ⟨_,(Finset.mem_filter.mp (incl hi)).1,
        (Finset.mem_filter.mp (incl hi)).2⟩,Finset.mem_biUnion.mpr ⟨!s.vertical,Finset.mem_univ _,?_⟩⟩
      exact Finset.mem_biUnion.mpr ⟨W,Finset.mem_filter.mpr ⟨win,small⟩,hi⟩
    rw [Finset.inter_eq_left.mpr (all.trans Finset.subset_union_left),size]
    omega
  · have count : t ≤ 4 * (W.filter (fun i => b i = !s.vertical)).card := by
      rw [← size]
      exact le_of_not_gt small
    refine count.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro i hi
    obtain ⟨mem,matchbit⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_inter.mpr ⟨mem,?_⟩
    by_cases iso : i ∈ T
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨iso,by rw [matchbit]; exact cross i (sub mem)⟩
    · apply Finset.mem_union_left
      rw [p.errors]
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨run.sub (sub mem),iso⟩)

/-- A long class on a closed straight passage contains at least one
error in eight. The at-most-one hypothesis applies across the whole
passage, before any detours. -/
theorem passage_long (p : Prepared h w ρ budget t k b T E)
    (run : Passage h b T U s) (j : ℤ) :
    let X := U.filter fun i => k i = j
    4*t ≤ X.card → X.card ≤ 8 * (X ∩ E).card := by
  let A := V.filter fun i => k i = j
  have sub : A ⊆ V := Finset.filter_subset _ _
  have eq : U.filter (fun i => k i = j) = U ∩ A := by
    ext i
    simp only [A,Finset.mem_filter,Finset.mem_inter]
    exact ⟨fun h => ⟨h.1,run.sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  let key := fun i => if s.vertical then (Q i).y.lo else (Q i).x.lo
  let act := if s.vertical then
      active A (fun i => (Q i).x.lo) (fun i => (Q i).x.hi) s.level false
    else active A (fun i => (Q i).y.lo) (fun i => (Q i).y.hi) s.level false
  have seq : consecutive act key (U ∩ A) := by
    have order := (shell_passage h s U run.sub run.meet run.span).2 A sub
    cases dir : s.vertical <;> simpa [act,key,dir] using order
  have inj : Set.InjOn key (↑(U ∩ A) : Set (Fin n)) := by
    intro i hi j hj equal
    have vi := sub (Finset.mem_inter.mp hi).2
    have vj := sub (Finset.mem_inter.mp hj).2
    by_contra diff
    cases dir : s.vertical
    · have e : (Q i).x.lo = (Q j).x.lo := by simpa [key,dir] using equal
      exact Set.disjoint_left.mp (h.x vi vj diff) (show (Q i).x.lo ∈ _ by simp [coordinates])
        (by rw [e]; simp [coordinates])
    · have e : (Q i).y.lo = (Q j).y.lo := by simpa [key,dir] using equal
      exact Set.disjoint_left.mp (h.y vi vj diff) (show (Q i).y.lo ∈ _ by simp [coordinates])
        (by rw [e]; simp [coordinates])
  dsimp only
  rw [eq]
  intro long
  apply long_run p.length inj seq long ((Finset.card_le_card Finset.inter_subset_right).trans run.hits)
  intro W hW ord size
  apply passage_window p run j W (hW.trans Finset.inter_subset_left) size
  have inc := hW.trans (Finset.inter_subset_right (s₁ := U) (s₂ := A))
  cases dir : s.vertical <;> simp [perAxis,windows] <;>
    exact ⟨inc,size,s.level,by simpa [act,key,dir] using ord⟩

end Lax610153Proofs
