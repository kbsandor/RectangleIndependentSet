import Lax610153Proofs.FastLiftParameters
import Lax610153Proofs.DiskReduction
import Lax610153Proofs.DiskSplitting
import Lax610153Proofs.RectangleReduction
import Lax610153Proofs.PrepareRectangles
import Lax610153Proofs.WeightedSegments

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.SegmentTrees Lax610153.Shells
open Lax610153.PreparedShells Lax610153.ShellWindows Lax610153.DiskCuts
open Lax610153.Dissection Lax610153.DynamicProgram Lax263307.WeightedIndependentSet
open scoped Classical

/-- The checked bounded-link construction has a quadratic bound on the
number of runs. Retaining that bound permits the padded segment budget. -/
theorem fast_local_cuts {n : ℕ} {R : Fin n → Box ℕ} {V : Family n}
    {F : Region} {Q : Fin n → Box ℝ}
    (rect : ∀ i, proper (R i)) (h : ShellFamily R V F Q) (b : Fin n → Bool)
    (T : Family n) (k q : ℕ)
    (tree : isolates (fun i => central (Q i) (h.size i) (b i)) T F k) :
    let B := (k+3)^2+1
    LocalCuts h b T B q (300000*(B+q)^2) := by
  let B := (k+3)^2+1
  let N := B+q
  have square : 9 ≤ (k+3)^2 := Nat.pow_le_pow_left (by omega : 3 ≤ k+3) 2
  have bigB : 10 ≤ B := by unfold B; omega
  have big : 2 ≤ N := by unfold N; omega
  have sq : N ≤ N^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  change LocalCuts h b T B q (300000*N^2)
  refine ⟨256*N,by omega,by omega,?_⟩
  intro P X disk inF cap sub fit current count
  by_cases small : sides P ≤ 224*N
  · obtain ⟨J,Y,part⟩ := corridor_partition disk_splitting rect h disk sub fit
      (Finset.card_pos.mp (by omega)) big small
    refine ⟨∅,∅,by simp,by simp,by simp,by simp,by simp,?_⟩
    intro D d _
    have empty : D = ∅ := Finset.Subset.antisymm d (Finset.empty_subset _)
    exact ⟨J,Y,empty.symm ▸ part⟩
  · obtain ⟨p,r,G,U,bal,dis,all,few,new,pass,draw⟩ := balanced_cut h b T disk inF
      (by omega) sub fit tree
    refine ⟨G,U,dis,all,(by unfold B; omega),new,pass,?_⟩
    intro D d amount
    exact balanced_partition disk_splitting h disk fit bal (draw D d) big (by omega) cap
      (by change 5*B+5*D.card+8+1 ≤ 7*N; unfold N; omega)

private theorem fast_prepare_shells {n : ℕ} {R : Fin n → Box ℕ} {V : Family n}
    {F : Region} {Q : Fin n → Box ℝ} (r : ℕ) (hr : 0 < r) (h : ShellFamily R V F Q)
    (w : Fin n → ℚ) (pos : ∀ i ∈ V, 0 < w i)
    (trees : ∀ b : Fin n → Bool, ∃ T ⊆ V,
      (1 - 1/(64*(r:ℚ))) * (∑ i ∈ V, w i) ≤ ∑ i ∈ T, w i ∧
      isolates (fun i => central (Q i) (h.size i) (b i)) T F (Lax610153.FastLift.budget r)) :
    ∃ t k b T E, t ≤ 2048*(Nat.log 2 r + 1) ∧
      Prepared h w (1 / (64*(r:ℚ))) (Lax610153.FastLift.budget r) t k b T E := by
  obtain ⟨t,ht,le,tail⟩ := window_scale r hr
  obtain ⟨k,hk⟩ := dyadic_classes w
  have dy := fun i hi => hk i (pos i hi)
  let eps := 1 / (64*(r:ℚ))
  have tail' : 8 * (t:ℝ)^2 * Real.exp (-(t:ℝ)/8) ≤ (eps:ℝ) := by
    unfold eps
    push_cast
    exact tail
  obtain ⟨b,small⟩ := choose_directions V Q w k dy t (by omega) eps tail'
  obtain ⟨T,sub,kept,tree⟩ := trees b
  let A := exceptional Q V t k b
  have incl : A ⊆ V := exceptional_subset _ _ _ _ _
  refine ⟨t,k,b,T,(V \ T) ∪ A,le,dy,ht,sub,tree,kept,rfl,
    Finset.union_subset Finset.sdiff_subset incl,?_⟩
  have overlap : 0 ≤ ∑ i ∈ (V \ T) ∩ A, w i :=
    Finset.sum_nonneg fun i hi => (pos i (incl (Finset.mem_inter.mp hi).2)).le
  have u : (∑ i ∈ (V \ T) ∪ A, w i) + (∑ i ∈ (V \ T) ∩ A, w i) =
      (∑ i ∈ V \ T, w i) + ∑ i ∈ A, w i := Finset.sum_union_inter
  have parts := Finset.sum_sdiff sub (f := w)
  change (∑ i ∈ A, w i) ≤ 1 / (64*(r:ℚ)) * ∑ i ∈ V, w i at small
  linarith only [u,overlap,small,kept,parts]

/-- The geometric and averaging parts of Lemma 3.2, as used by the disk recursion. -/
theorem representatives_of_segment_bound {n : ℕ} {R : Fin n → Box ℕ} {V : Family n}
    {F : Region} {Q : Fin n → Box ℝ} (r : ℕ) (hr : 0 < r) (h : ShellFamily R V F Q)
    (w : Fin n → ℚ) (pos : ∀ i ∈ V, 0 < w i) (fr : IsFrame R F)
    (segments : ∀ (ι : Type) (B : Box ℝ), proper B →
      SegmentBound ι B (1 / (64*(r:ℚ))) (Lax610153.FastLift.budget r)) :
    ∃ t k b T E, t ≤ 2048*(Nat.log 2 r + 1) ∧
      Prepared h w (1 / (64*(r:ℚ))) (Lax610153.FastLift.budget r) t k b T E := by
  have trees (b : Fin n → Bool) : ∃ T ⊆ V,
      (1 - 1/(64*(r:ℚ))) * (∑ i ∈ V, w i) ≤ ∑ i ∈ T, w i ∧
      isolates (fun i => central (Q i) (h.size i) (b i)) T F (Lax610153.FastLift.budget r) := by
    obtain ⟨⟨B,properB,rfl⟩,_⟩ := fr
    exact weighted_segments properB (free_representatives h b) w (fun i hi => (pos i hi).le)
      (segments _ B properB)
  exact fast_prepare_shells r hr h w pos trees

/-- The faster per-accuracy structural statement follows from the open
segment bound at that accuracy. All other geometric inputs are proved. -/
theorem fast_lift_grid (r : ℕ) (positive : 0 < r)
    (segments : ∀ (ι : Type) (B : Box ℝ), proper B →
      SegmentBound ι B (1 / (64*(r:ℚ))) (Lax610153.FastLift.budget r)) :
    GridDissectionBound (1 / (r : ℚ)) (Lax610153.FastLift.width r) := by
  intro n R properR w nn F fr S ind
  let V := S.filter fun i => 0 < w i
  have sub : V ⊆ S := Finset.filter_subset _ _
  have pos : ∀ i ∈ V, 0 < w i := fun _ hi => (Finset.mem_filter.mp hi).2
  have same : (∑ i ∈ V, w i) = ∑ i ∈ S, w i := by
    apply Finset.sum_subset sub
    intro i hi miss
    exact le_antisymm (le_of_not_gt (fun lt => miss (Finset.mem_filter.mpr ⟨hi,lt⟩))) (nn i)
  have independent : (graph R).IsIndepSet V :=
    fun i hi j hj ne => ind (sub hi) (sub hj) ne
  have shells : ∃ Q, ShellFamily R V F Q := by
    obtain ⟨⟨B,size,rfl⟩,inside⟩ := fr
    exact make_shells size properR inside independent
  obtain ⟨Q,h⟩ := shells
  obtain ⟨t,k,b,T,E,small,p⟩ := representatives_of_segment_bound r positive h w pos fr segments
  let P := Lax610153.FastLift.budget r
  let B := (P+3)^2+1
  have localStep := fast_local_cuts properR h b T P (100*B*t*r) p.tree
  obtain ⟨Z,within,tree,paid⟩ := disk_recursion properR fr p nn positive localStep
  refine ⟨Z,within.trans sub,?_,widen_rectangle_tree tree (fast_lift_width r positive t small)⟩
  have total := allowance_bound w V E r positive p.loss p.sub
  change (1 - 1 / (r:ℚ)) * (∑ i ∈ S, w i) ≤ ∑ i ∈ Z, w i
  rw [← same]
  linarith only [paid,total]

theorem fast_lift (r : ℕ) (positive : 0 < r)
    (segments : ∀ (ι : Type) (B : Box ℝ), proper B →
      SegmentBound ι B (1 / (64*(r:ℚ))) (Lax610153.FastLift.budget r)) :
    DissectionBound (1 / (r : ℚ)) (Lax610153.FastLift.width r) := by
  intro n a R ok
  exact fast_lift_grid r positive segments (rankBox a R) (rank_proper a R ok)

end Lax610153Proofs
