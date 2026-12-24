import Lax610153Proofs.GapCells
import Lax610153Proofs.GapSep
import Lax610153Proofs.SlabChain

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking

private theorem interval_constant {l r a b x z : ℝ} (lo : a ∉ Set.Ioo l r)
    (hi : b ∉ Set.Ioo l r) (hx : x ∈ Set.Ioo l r) (hz : z ∈ Set.Ioo l r) :
    x ∈ Set.Icc a b ↔ z ∈ Set.Icc a b := by
  have transfer {x z : ℝ} (hx : x ∈ Set.Ioo l r) (hz : z ∈ Set.Ioo l r)
      (held : x ∈ Set.Icc a b) : z ∈ Set.Icc a b := by
    constructor
    · by_contra! above
      exact lo ⟨hz.1.trans above, held.1.trans_lt hx.2⟩
    · by_contra! below
      exact hi ⟨hx.1.trans_le held.2, below.trans hz.2⟩
  exact ⟨transfer hx hz,transfer hz hx⟩

private theorem section_roof {S : Set ℝ} (closed : IsClosed S) (bounded : BddAbove S)
    {y : ℝ} (base : y ∈ interior S) :
    ∃ w > y, Set.Icc y w ⊆ S ∧ w ∈ closure Sᶜ := by
  obtain ⟨M,hM⟩ := bounded
  let shift (t : ℝ) := y+t
  let E := shift ⁻¹' closure Sᶜ
  let r := max (M-y) 0 + 1
  have positive : 0 < r := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  have cShift : Continuous shift := continuous_const.add continuous_id
  have outside : shift r ∉ S := by
    intro hit
    have lower : M < shift r := by
      dsimp [shift,r]
      linarith [le_max_left (M-y) 0]
    exact lower.not_ge (hM hit)
  have start : 0 ∉ E := by
    rw [interior_eq_compl_closure_compl] at base
    simpa [E,shift] using base
  have finish : r ∈ E := subset_closure outside
  obtain ⟨t,ht,top,clear⟩ := first_contact (isClosed_closure.preimage cShift) start positive finish
  let w := shift t
  have wy : y < w := lt_add_of_pos_right _ ht.1
  have pass : Set.Ico y w ⊆ S := by
    intro z hz
    by_contra outside
    have pre : z-y ∈ Set.Ico (0 : ℝ) t := by
      refine ⟨sub_nonneg.mpr hz.1,?_⟩
      have upper : z < y+t := hz.2
      linarith
    have witness : shift (z-y) = z := by dsimp [shift]; ring
    exact clear (z-y) pre (show shift (z-y) ∈ closure Sᶜ from witness.symm ▸ subset_closure outside)
  have full : Set.Icc y w ⊆ S := by
    rw [← closure_Ico wy.ne]
    exact closure_minimal pass closed
  exact ⟨w,wy,full,top⟩

/-- An open horizontal interval inside a rectangular region supports a
smaller closed band reaching a flat part of its upper frontier. -/
theorem flat_roof {P : Region} (reg : IsRegion P) {a d y : ℝ} (ad : a < d)
    (inside : ∀ z ∈ Set.Ioo a d, (z,y) ∈ interior P) :
    ∃ b c w : ℝ, a < b ∧ b < c ∧ c < d ∧ y < w ∧
      (Set.Icc b c ×ˢ Set.Icc y w : Region) ⊆ P ∧
      (Set.Icc b c ×ˢ ({w} : Set ℝ) : Region) ⊆ frontier P := by
  have closedP := region_isClosed reg
  obtain ⟨k,R,_,description⟩ := reg
  let X := Set.range (fun i : Fin k => (R i).x.lo) ∪ Set.range (fun i : Fin k => (R i).x.hi)
  let E := X ∩ Set.Ioo a d
  have finiteX : X.Finite := (Set.finite_range _).union (Set.finite_range _)
  have finiteE : E.Finite := finiteX.subset Set.inter_subset_left
  obtain ⟨I,_,_,shape,_,cover,_⟩ :=
    gap_cells ad finiteE (show E ⊆ Set.Ioo a d from Set.inter_subset_right)
  obtain ⟨j,hj,_⟩ := cover a ⟨le_rfl,ad.le⟩
  obtain ⟨aj,width,jd,_,_,gap⟩ := shape j hj
  have noCoord : Disjoint (Set.Ioo j.1 j.2) X := by
    apply Set.disjoint_left.mpr
    intro t ht tx
    exact Set.disjoint_left.mp gap ht ⟨tx,aj.trans_lt ht.1,ht.2.trans_le jd⟩
  obtain ⟨b,lb,br⟩ := exists_between width
  obtain ⟨c,bc,cr⟩ := exists_between br
  have inB : b ∈ Set.Ioo a d := ⟨aj.trans_lt lb, br.trans_le jd⟩
  have const (z : ℝ) (hz : z ∈ Set.Icc b c) (v : ℝ) : (z,v) ∈ P ↔ (b,v) ∈ P := by
    have xz : z ∈ Set.Ioo j.1 j.2 := ⟨lb.trans_le hz.1,hz.2.trans_lt cr⟩
    have same (i : Fin k) : z ∈ Set.Icc (R i).x.lo (R i).x.hi ↔
        b ∈ Set.Icc (R i).x.lo (R i).x.hi :=
      interval_constant
        (fun hit => Set.disjoint_left.mp noCoord hit (Or.inl (Set.mem_range_self i)))
        (fun hit => Set.disjoint_left.mp noCoord hit (Or.inr (Set.mem_range_self i)))
        xz ⟨lb,br⟩
    rw [description]
    constructor
    · intro hit
      obtain ⟨i,loc⟩ := Set.mem_iUnion.mp hit
      exact Set.mem_iUnion.mpr ⟨i,(same i).mp loc.1,loc.2⟩
    · intro hit
      obtain ⟨i,loc⟩ := Set.mem_iUnion.mp hit
      exact Set.mem_iUnion.mpr ⟨i,(same i).mpr loc.1,loc.2⟩
  let vertical (z v : ℝ) : Point := (z,v)
  let S := vertical b ⁻¹' P
  have continuousLine (z : ℝ) : Continuous (vertical z) := continuous_const.prodMk continuous_id
  have closedS : IsClosed S := closedP.preimage (continuousLine b)
  have upper : BddAbove S := by
    obtain ⟨M,hM⟩ := (Set.finite_range (fun i : Fin k => (R i).y.hi)).bddAbove
    refine ⟨M,fun t ht => ?_⟩
    change (b,t) ∈ P at ht
    rw [description] at ht
    obtain ⟨i,atI⟩ := Set.mem_iUnion.mp ht
    exact atI.2.2.trans (hM (Set.mem_range_self i))
  have base : y ∈ interior S := by
    have pass : vertical b ⁻¹' interior P ⊆ S := fun t ht =>
      (show (b,t) ∈ P from interior_subset (show (b,t) ∈ interior P from ht))
    exact (interior_maximal pass (isOpen_interior.preimage (continuousLine b))) (inside b inB)
  obtain ⟨w,yw,full,out⟩ := section_roof closedS upper base
  refine ⟨b,c,w,inB.1,bc,cr.trans_le jd,yw,?_,?_⟩
  · rintro ⟨z,v⟩ ⟨hz,hv⟩
    exact (const z hz v).mpr (full hv)
  · rintro ⟨z,v⟩ ⟨hz,hv⟩
    have same : v = w := Set.mem_singleton_iff.mp hv
    subst v
    have wMem : w ∈ S := full ⟨yw.le,le_rfl⟩
    have maps : Set.MapsTo (vertical z) Sᶜ Pᶜ := fun t out hit => out ((const z hz t).mp hit)
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure ((const z hz w).mpr wMem),maps.closure (continuousLine z) out⟩

end Lax610153Proofs
