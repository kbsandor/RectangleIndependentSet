import Lax610153.Shortcuts
import Mathlib.Order.Interval.Set.UnorderedInterval

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Shells Lax610153.Guides Lax610153.DiskCuts Lax610153.LinkChains
open Lax610153.Shortcuts

theorem related_symm {n : ℕ} {A : Family n} {Q : Fin n → Box ℝ} {p q : Point}
    (pq : related A Q p q) : related A Q q p := by
  rcases pq with same | ⟨i,hi,hp,hq⟩
  · exact Or.inl same.symm
  · exact Or.inr ⟨i,hi,hq,hp⟩

/-- Points cannot share two different shell classes because the closed
shells of the witness family are disjoint. -/
theorem related_trans {n : ℕ} {R : Fin n → Box ℕ} {A V : Family n} {F : Region}
    {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) (sub : A ⊆ V)
    {p q r : Point} (pq : related A Q p q) (qr : related A Q q r) : related A Q p r := by
  rcases pq with rfl | ⟨i,hi,atP,atQ⟩
  · exact qr
  rcases qr with rfl | ⟨j,hj,atQ',atR⟩
  · exact Or.inr ⟨i,hi,atP,atQ⟩
  have same : i = j := by
    by_contra diff
    exact Set.disjoint_left.mp (h.separate (sub hi) (sub hj) diff) atQ atQ'
  exact Or.inr ⟨i,hi,atP,same.symm ▸ atR⟩

private theorem real_interval_endpoint {x y : ℝ} {O : Set ℝ}
    (ne : x ≠ y) (openO : IsOpen O) (hx : x ∈ O) :
    ∃ z ∈ Set.uIcc x y, z ∈ O ∧ z ≠ x := by
  obtain ⟨l,u,near,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (openO.mem_nhds hx)
  rcases lt_or_gt_of_ne ne with before | after
  · obtain ⟨z,xz,endZ⟩ := exists_between (lt_min before near.2)
    have zy := endZ.trans_le (min_le_left _ _)
    have zu := endZ.trans_le (min_le_right _ _)
    refine ⟨z,?_,sub ⟨near.1.trans xz,zu⟩,xz.ne'⟩
    rw [Set.uIcc_of_le before.le]
    exact ⟨xz.le,zy.le⟩
  · obtain ⟨z,startZ,zx⟩ := exists_between (max_lt after near.1)
    have yz := (le_max_left _ _).trans_lt startZ
    have lz := (le_max_right _ _).trans_lt startZ
    refine ⟨z,?_,sub ⟨lz,zx.trans near.2⟩,zx.ne⟩
    rw [Set.uIcc_of_ge after.le]
    exact ⟨yz.le,zx.le⟩

private theorem endpoint_not_isolated {p q : Point} {O : Region}
    (ne : p ≠ q) (openO : IsOpen O) (hp : p ∈ O) :
    ∃ z ∈ Set.uIcc p q, z ∈ O ∧ z ≠ p := by
  by_cases first : p.1 = q.1
  · let along (y : ℝ) : Point := (p.1,y)
    have continuous : Continuous along := continuous_const.prodMk continuous_id
    have second : p.2 ≠ q.2 := fun eq => ne (Prod.ext first eq)
    have near : p.2 ∈ along ⁻¹' O := hp
    obtain ⟨y,hy,held,diff⟩ := real_interval_endpoint second (openO.preimage continuous) near
    refine ⟨along y,?_,held,fun eq => diff (congrArg Prod.snd eq)⟩
    rw [Set.uIcc_prod_eq]
    exact ⟨Set.left_mem_uIcc,hy⟩
  · let along (x : ℝ) : Point := (x,p.2)
    have continuous : Continuous along := continuous_id.prodMk continuous_const
    have near : p.1 ∈ along ⁻¹' O := hp
    obtain ⟨x,hx,held,diff⟩ := real_interval_endpoint first (openO.preimage continuous) near
    refine ⟨along x,?_,held,fun eq => diff (congrArg Prod.fst eq)⟩
    rw [Set.uIcc_prod_eq]
    exact ⟨hx,Set.left_mem_uIcc⟩

private theorem tight_endpoint_boundary {n : ℕ} {A : Family n} {Q : Fin n → Box ℝ}
    {p q : Point} (ne : p ≠ q)
    (unique : ∀ z ∈ Set.uIcc p q, related A Q p z → z = p) :
    ∀ i ∈ A, p ∉ interior (boxSet (Q i)) := by
  intro i hi inside
  obtain ⟨z,on,small,diff⟩ := endpoint_not_isolated ne isOpen_interior inside
  exact diff (unique z on (Or.inr ⟨i,hi,interior_subset inside,interior_subset small⟩))

/-- If the two endpoint classes have no other contacts on the link,
neither endpoint can lie in the interior of a shortened shell. -/
theorem tight_of_ends {n : ℕ} {R : Fin n → Box ℕ} {A V : Family n} {F : Region}
    {Q : Fin n → Box ℝ} (_h : ShellFamily R V F Q) (_sub : A ⊆ V) {p q : Point}
    (_axis : aligned p q) (ne : p ≠ q)
    (left : ∀ z ∈ Set.uIcc p q, related A Q p z → z = p)
    (right : ∀ z ∈ Set.uIcc p q, related A Q q z → z = q) : tight A Q p q := by
  refine ⟨fun rel => ne (left q Set.right_mem_uIcc rel).symm,left,right,fun i hi => ?_⟩
  exact ⟨tight_endpoint_boundary ne left i hi,
    tight_endpoint_boundary ne.symm (by rwa [Set.uIcc_comm]) i hi⟩

/-- A marked point cannot be identified with a different point by
contracting fresh shells. -/
theorem related_marked {n : ℕ} {R : Fin n → Box ℕ} {V : Family n} {F P : Region}
    {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) {p q : Point}
    (mark : p ∈ marked P V Q) (rel : related (fresh V Q P) Q p q) : p = q := by
  classical
  rcases rel with same | ⟨i,hi,atP,_⟩
  · exact same
  have data := Finset.mem_filter.mp hi
  rcases mark with rim | shell
  · exact (rim.2 (data.2 atP)).elim
  · obtain ⟨j,hj,pj⟩ := Set.mem_iUnion₂.mp shell
    obtain ⟨jV,notFresh⟩ := Finset.mem_sdiff.mp hj
    by_cases same : i = j
    · exact (notFresh (same ▸ hi)).elim
    · exact (Set.disjoint_left.mp (h.separate data.1 jV same) atP pj).elim

end Lax610153Proofs
