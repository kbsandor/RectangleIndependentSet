import Lax610153.Lines
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Separation.Basic

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Lines Lax610153.Spines
open scoped Topology

private theorem sample_parameters {ι : Type} (S : ι → Segment) (F : Finset ℝ)
    (V : Finset ι) :
    ∃ t : ι → ℝ, (∀ i ∈ V, t i ∈ Set.Ioo (S i).lo (S i).hi ∧ t i ∉ F) ∧
      Set.InjOn t (V : Set ι) := by
  classical
  induction V using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a U fresh ih =>
    obtain ⟨t,legal,distinct⟩ := ih
    let forbidden := F ∪ U.image t
    have dense : Dense (forbidden : Set ℝ)ᶜ := by
      simpa [Set.sdiff_eq] using (dense_univ.sdiff_finite (Finset.finite_toSet forbidden))
    obtain ⟨x,inInterval,away⟩ := dense.inter_open_nonempty _ isOpen_Ioo
      (Set.nonempty_Ioo.mpr (S a).length_pos)
    have avoidF : x ∉ F := fun hx => away (Finset.mem_union_left _ hx)
    have avoidPrev (j : ι) (hj : j ∈ U) : x ≠ t j := by
      intro eq
      exact away (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,hj,eq.symm⟩))
    refine ⟨Function.update t a x, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa using And.intro inInterval avoidF
      · have ne : i ≠ a := fun eq => fresh (eq ▸ hi)
        simpa [Function.update_of_ne ne] using legal i hi
    · intro i hi j hj eq
      rcases Finset.mem_insert.mp hi with rfl | hiU
      · rcases Finset.mem_insert.mp hj with rfl | hjU
        · rfl
        · have ne : j ≠ i := fun h => fresh (h ▸ hjU)
          simp [Function.update_of_ne ne] at eq
          exact (avoidPrev j hjU eq).elim
      · have ni : i ≠ a := fun h => fresh (h ▸ hiU)
        rcases Finset.mem_insert.mp hj with rfl | hjU
        · simp [Function.update_of_ne ni] at eq
          exact (avoidPrev i hiU eq.symm).elim
        · have nj : j ≠ a := fun h => fresh (h ▸ hjU)
          simp [Function.update_of_ne ni,Function.update_of_ne nj] at eq
          exact distinct hiU hjU eq

private theorem separated_samples {ι : Type} {S : ι → Segment} {V : Finset ι}
    (supports : (V : Set ι).Pairwise fun i j => ¬onLine (S i) (S j)) :
    ∃ p : ι → Point, (∀ i ∈ V, p i ∈ points (S i)) ∧
      Set.InjOn (fun i => (p i).1) (V : Set ι) ∧
      Set.InjOn (fun i => (p i).2) (V : Set ι) := by
  classical
  let F := V.image fun i => (S i).level
  obtain ⟨t,legal,distinct⟩ := sample_parameters S F V
  let p (i : ι) : Point :=
    if (S i).vertical then ((S i).level,t i) else (t i,(S i).level)
  have member (i : ι) (hi : i ∈ V) : p i ∈ points (S i) := by
    have strict := (legal i hi).1
    have closed : t i ∈ Set.Icc (S i).lo (S i).hi := ⟨strict.1.le,strict.2.le⟩
    cases h : (S i).vertical <;> simp [p,points,trace,h,closed]
  have apart (i j : ι) (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j) :
      (p i).1 ≠ (p j).1 ∧ (p i).2 ≠ (p j).2 := by
    have free : t i ≠ t j := fun eq => ne (distinct hi hj eq)
    have away (i j : ι) (hi : i ∈ V) (hj : j ∈ V) : t i ≠ (S j).level := by
      intro eq
      exact (legal i hi).2 (Finset.mem_image.mpr ⟨j,hj,eq.symm⟩)
    have fixed (h : (S i).vertical = (S j).vertical) : (S i).level ≠ (S j).level :=
      fun eq => supports hi hj ne ⟨h.symm,eq.symm⟩
    cases vi : (S i).vertical <;> cases vj : (S j).vertical
    · simpa [p,vi,vj] using And.intro free (fixed (vi.trans vj.symm))
    · simpa [p,vi,vj] using And.intro (away i j hi hj) (Ne.symm (away j i hj hi))
    · simpa [p,vi,vj] using And.intro (Ne.symm (away j i hj hi)) (away i j hi hj)
    · simpa [p,vi,vj] using And.intro (fixed (vi.trans vj.symm)) free
  exact ⟨p,member,
    fun _ hi _ hj eq => Classical.byContradiction (fun ne => (apart _ _ hi hj ne).1 eq),
    fun _ hi _ hj eq => Classical.byContradiction (fun ne => (apart _ _ hi hj ne).2 eq)⟩

private noncomputable def sampleInterval (a δ : ℝ) : Set ℝ := Set.Ioo (a - δ/2) (a + δ/2)

private theorem sample_intervals_apart {ι : Type} (V : Finset ι) (f : ι → ℝ)
    (injective : Set.InjOn f (V : Set ι)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (V : Set ι).PairwiseDisjoint (fun i => sampleInterval (f i) δ) := by
  have separated {a b δ : ℝ} (h : δ < b-a) :
      Disjoint (sampleInterval a δ) (sampleInterval b δ) :=
    Set.disjoint_left.mpr fun z hz hw => by
      change a-δ/2 < z ∧ z < a+δ/2 at hz
      change b-δ/2 < z ∧ z < b+δ/2 at hw
      linarith [hz.2, hw.1]
  have each : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
      Disjoint (sampleInterval (f i) δ) (sampleInterval (f j) δ) := by
    apply (Filter.eventually_all_finset V).2
    intro i hi
    apply (Filter.eventually_all_finset V).2
    intro j hj
    by_cases diff : i ≠ j
    · rcases lt_or_gt_of_ne (fun eq => diff (injective hi hj eq)) with order | order
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr order)] with δ near _
        exact separated near.2
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr order)] with δ near _
        exact (separated near.2).symm
    · exact Filter.Eventually.of_forall fun _ ne => (diff ne).elim
  exact each.mono (fun _ h _ hi _ hj ne => h _ hi _ hj ne)

/-- Choose interior sample boxes for segments on distinct parallel
supports, with both coordinate projections separated between boxes. -/
theorem group_witnesses {ι : Type} {S : ι → Segment} {V : Finset ι} {P : Region}
    (supports : (V : Set ι).Pairwise fun i j => ¬onLine (S i) (S j))
    (inside : ∀ i ∈ V, points (S i) ⊆ interior P) :
    ∃ B : ι → Region,
      (∀ i ∈ V, IsOpen (B i) ∧ IsConnected (B i) ∧ B i ⊆ interior P ∧
        (B i ∩ points (S i)).Nonempty) ∧
      ∀ i ∈ V, ∀ j ∈ V, i ≠ j → ∀ p ∈ B i, ∀ q ∈ B j, p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  obtain ⟨p,mem,distinctX,distinctY⟩ := separated_samples supports
  have room : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ V, Metric.ball (p i) δ ⊆ interior P := by
    apply (Filter.eventually_all_finset V).2
    intro i hi
    obtain ⟨e,pos,sub⟩ := Metric.isOpen_iff.mp isOpen_interior (p i) (inside i hi (mem i hi))
    filter_upwards [Ioo_mem_nhdsGT pos] with δ near
    exact (Metric.ball_subset_ball near.2.le).trans sub
  have positive : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with δ near using near.1
  have coordinateRoom := (sample_intervals_apart V (fun i => (p i).1) distinctX).and
    (sample_intervals_apart V (fun i => (p i).2) distinctY)
  obtain ⟨δ,pos,contains,horizontal,vertical⟩ := (positive.and (room.and coordinateRoom)).exists
  let B (i : ι) := sampleInterval (p i).1 δ ×ˢ sampleInterval (p i).2 δ
  refine ⟨B, ?_, ?_⟩
  · intro i hi
    have interval (a : ℝ) : a-δ/2 < a+δ/2 := by linarith
    refine ⟨isOpen_Ioo.prod isOpen_Ioo, (isConnected_Ioo (interval _)).prod
      (isConnected_Ioo (interval _)), ?_, ?_⟩
    · intro z hz
      apply contains i hi
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_lt,abs_lt]
      change ((p i).1-δ/2 < z.1 ∧ z.1 < (p i).1+δ/2) ∧
        ((p i).2-δ/2 < z.2 ∧ z.2 < (p i).2+δ/2) at hz
      exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
        ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
    · refine ⟨p i, ?_, mem i hi⟩
      change ((p i).1-δ/2 < (p i).1 ∧ (p i).1 < (p i).1+δ/2) ∧
        ((p i).2-δ/2 < (p i).2 ∧ (p i).2 < (p i).2+δ/2)
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · intro i hi j hj ne u hu v hv
    exact ⟨fun eq => Set.disjoint_left.mp (horizontal hi hj ne) hu.1 (eq.symm ▸ hv.1),
      fun eq => Set.disjoint_left.mp (vertical hi hj ne) hu.2 (eq.symm ▸ hv.2)⟩

end Lax610153Proofs
