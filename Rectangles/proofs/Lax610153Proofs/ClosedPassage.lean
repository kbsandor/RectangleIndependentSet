import Lax610153.PreparedShells
import Lax610153Proofs.Rays
import Mathlib.Topology.Order.Compact

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.Extensions Lax610153.Shells Lax610153.PreparedShells
open scoped Classical

private def alongAxis (s : Segment) (Q : Box ℝ) : Interval ℝ :=
  if s.vertical then Q.y else Q.x

private def crossAxis (s : Segment) (Q : Box ℝ) : Interval ℝ :=
  if s.vertical then Q.x else Q.y

private theorem along_box_iff {s : Segment} {Q : Box ℝ} {x : ℝ} :
    along s x ∈ boxSet Q ↔
      x ∈ Set.Icc (alongAxis s Q).lo (alongAxis s Q).hi ∧
        s.level ∈ Set.Icc (crossAxis s Q).lo (crossAxis s Q).hi := by
  cases hv : s.vertical <;> simp [along,boxSet,alongAxis,crossAxis,hv] <;> tauto

private theorem closed_passage_axis {s : Segment} {Q : Box ℝ}
    (ends : along s s.lo ∉ boxSet Q ∧ along s s.hi ∉ boxSet Q)
    (meet : (points s ∩ boxSet Q).Nonempty) :
    s.lo < (alongAxis s Q).lo ∧ (alongAxis s Q).hi < s.hi := by
  obtain ⟨p,hp,hQ⟩ := meet
  obtain ⟨x,hx,rfl⟩ := on_rod hp
  obtain ⟨alongMem,crossMem⟩ := along_box_iff.mp hQ
  constructor
  · by_contra! before
    exact ends.1 (along_box_iff.mpr ⟨⟨before,hx.1.trans alongMem.2⟩,crossMem⟩)
  · by_contra! after
    exact ends.2 (along_box_iff.mpr ⟨⟨alongMem.1.trans hx.2,after⟩,crossMem⟩)

/-- If a straight segment meets a box and its endpoints are outside
the closed box, it spans the full varying-coordinate interval. -/
theorem closed_passage_span {s : Segment} {Q : Box ℝ}
    (ends : along s s.lo ∉ boxSet Q ∧ along s s.hi ∉ boxSet Q)
    (meet : (points s ∩ boxSet Q).Nonempty) :
    if s.vertical then s.lo < Q.y.lo ∧ Q.y.hi < s.hi
    else s.lo < Q.x.lo ∧ Q.x.hi < s.hi := by
  have spans := closed_passage_axis ends meet
  cases hv : s.vertical <;> simpa [hv,alongAxis] using spans

/-- The closed line section, including contacts on the sides of the
box, is contained in the segment. -/
theorem closed_passage {s : Segment} {Q : Box ℝ}
    (ends : along s s.lo ∉ boxSet Q ∧ along s s.hi ∉ boxSet Q)
    (meet : (points s ∩ boxSet Q).Nonempty) :
    Set.range (along s) ∩ boxSet Q ⊆ points s := by
  obtain ⟨lo,hi⟩ := closed_passage_axis ends meet
  rintro _ ⟨⟨x,rfl⟩,inBox⟩
  have loc := (along_box_iff.mp inBox).1
  exact along_mem.mpr ⟨lo.le.trans loc.1,loc.2.trans hi.le⟩

/-- A run with both ends clear collects exactly the shells it meets
and fully spans their closed sections. -/
theorem passage_of_clear_ends {n : ℕ} {R : Fin n → Box ℕ} {V : Family n} {F : Region}
    {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) (b : Fin n → Bool) (T : Family n)
    (s : Segment) (ends : ∀ i ∈ V, along s s.lo ∉ boxSet (Q i) ∧ along s s.hi ∉ boxSet (Q i))
    (hits : (T.filter fun i => (points s ∩ points (central (Q i) (h.size i) (b i))).Nonempty).card ≤ 1) :
    Passage h b T (V.filter fun i => (points s ∩ boxSet (Q i)).Nonempty) s := by
  refine ⟨Finset.filter_subset _ _,fun i hi => ?_,?_,hits⟩
  · exact ⟨fun hit => (Finset.mem_filter.mp hit).2,fun hit => Finset.mem_filter.mpr ⟨hi,hit⟩⟩
  · intro i hi
    obtain ⟨mem,meet⟩ := Finset.mem_filter.mp hi
    have spans := closed_passage_span (ends i mem) meet
    cases hv : s.vertical
    · simp only [hv,if_false,Bool.false_eq_true] at spans ⊢
      exact ⟨spans.1.le,spans.2.le⟩
    · simp only [hv,if_true] at spans ⊢
      exact ⟨spans.1.le,spans.2.le⟩

/-- Shortening one end of an interval removes the unique closed
interval containing that endpoint and retains every point of contact
with all other intervals. Finiteness gives an open gap after the
cutoff even if some untouched interval lies very close to it. -/
theorem trim_left_intervals {ι : Type} (V : Finset ι) (I : ι → Set ℝ)
    (compact : ∀ i ∈ V, IsCompact (I i)) (ord : ∀ i ∈ V, (I i).OrdConnected)
    (apart : (V : Set ι).PairwiseDisjoint I) {l r : ℝ} (lr : l < r)
    (different : ∀ i ∈ V, l ∈ I i → r ∉ I i) :
    ∃ a : ℝ, l ≤ a ∧ a < r ∧ (∀ i ∈ V, a ∉ I i) ∧
      ∀ i ∈ V, (l ∈ I i → Disjoint (Set.Icc a r) (I i)) ∧
        (l ∉ I i → Set.Icc a r ∩ I i = Set.Icc l r ∩ I i) := by
  classical
  by_cases starts : ∃ i ∈ V, l ∈ I i
  · obtain ⟨i,hi,inLeft⟩ := starts
    obtain ⟨q,inK,last⟩ := (compact i hi).exists_isGreatest ⟨l,inLeft⟩
    have qWithin : q < r := by
      by_contra! late
      exact different i hi inLeft ((ord i hi).out inLeft inK ⟨lr.le,late⟩)
    let other : Set ℝ := ⋃ j ∈ V.erase i, I j
    have closed : IsClosed other := (V.erase i).finite_toSet.isClosed_biUnion
      fun j hj => (compact j (Finset.mem_erase.mp hj).2).isClosed
    have qFree : q ∈ otherᶜ := by
      intro occurs
      obtain ⟨j,hj,inJ⟩ := Set.mem_iUnion₂.mp occurs
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
      exact Set.disjoint_left.mp (apart mem hi ne) inJ inK
    obtain ⟨u,v,hq,gap⟩ := mem_nhds_iff_exists_Ioo_subset.mp (closed.isOpen_compl.mem_nhds qFree)
    obtain ⟨a,qa,reach⟩ := exists_between (lt_min qWithin hq.2)
    have ar : a < r := reach.trans_le (min_le_left _ _)
    have av : a < v := reach.trans_le (min_le_right _ _)
    have excluded {x : ℝ} (after : q < x) (before : x ≤ a) {j : ι}
        (hj : j ∈ V) (ne : j ≠ i) : x ∉ I j := by
      intro hx
      exact gap ⟨hq.1.trans after,before.trans_lt av⟩
        (Set.mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨ne,hj⟩,hx⟩)
    refine ⟨a,(last inLeft).trans qa.le,ar,?_,?_⟩
    · intro j hj
      by_cases eq : j = i
      · subst j
        exact fun h => qa.not_ge (last h)
      · exact excluded qa le_rfl hj eq
    · intro j hj
      constructor
      · intro start
        have same : j = i := by
          by_contra different
          exact Set.disjoint_left.mp (apart hj hi different) start inLeft
        subst j
        exact Set.disjoint_left.mpr (fun _ hx hI => qa.not_ge (hx.1.trans (last hI)))
      · intro notLeft
        have ne : j ≠ i := fun eq => notLeft (eq.symm ▸ inLeft)
        refine Set.Subset.antisymm (fun x hx => ⟨⟨(last inLeft).trans (qa.le.trans hx.1.1),hx.1.2⟩,hx.2⟩) ?_
        intro x hx
        have qx : q < x := by
          by_contra! small
          exact Set.disjoint_left.mp (apart hj hi ne) hx.2
            ((ord i hi).out inLeft inK ⟨hx.1.1,small⟩)
        have lower : a ≤ x := by
          by_contra! tooShort
          exact excluded qx tooShort.le hj ne hx.2
        exact ⟨⟨lower,hx.1.2⟩,hx.2⟩
  · refine ⟨l,le_rfl,lr,fun i hi hit => starts ⟨i,hi,hit⟩,?_⟩
    exact fun i hi => ⟨fun hit => (starts ⟨i,hi,hit⟩).elim,fun _ => rfl⟩

/-- Remove both endpoint intervals of a straight passage. Every point
of contact with the remaining intervals is preserved. -/
theorem trim_end_intervals {ι : Type} (V : Finset ι) (I : ι → Set ℝ)
    (compact : ∀ i ∈ V, IsCompact (I i)) (ord : ∀ i ∈ V, (I i).OrdConnected)
    (apart : (V : Set ι).PairwiseDisjoint I) {l r : ℝ} (lr : l < r)
    (different : ∀ i ∈ V, l ∈ I i → r ∉ I i) :
    ∃ a b : ℝ, l ≤ a ∧ a < b ∧ b ≤ r ∧ (∀ i ∈ V, a ∉ I i ∧ b ∉ I i) ∧
      ∀ i ∈ V, ((l ∈ I i ∨ r ∈ I i) → Disjoint (Set.Icc a b) (I i)) ∧
        (l ∉ I i → r ∉ I i → Set.Icc a b ∩ I i = Set.Icc l r ∩ I i) := by
  obtain ⟨a,la,ar,aClear,aData⟩ := trim_left_intervals V I compact ord apart lr different
  let N (i : ι) := (fun x : ℝ => -x) '' I i
  have reflection {i : ι} {x : ℝ} : x ∈ N i ↔ -x ∈ I i := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · exact fun h => ⟨-x,h,neg_neg _⟩
  have compactN : ∀ i ∈ V, IsCompact (N i) := fun i hi => (compact i hi).image continuous_neg
  have ordN : ∀ i ∈ V, (N i).OrdConnected := by
    intro i hi
    constructor
    intro u hu v hv x hx
    exact reflection.mpr ((ord i hi).out (reflection.mp hv) (reflection.mp hu)
      ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩)
  have apartN : (V : Set ι).PairwiseDisjoint N := by
    intro i hi j hj diff
    exact Set.disjoint_left.mpr (fun _ hx hy =>
      Set.disjoint_left.mp (apart hi hj diff) (reflection.mp hx) (reflection.mp hy))
  have endN : ∀ i ∈ V, -r ∈ N i → -a ∉ N i := by
    intro i hi _ out
    exact aClear i hi (by simpa using reflection.mp out)
  obtain ⟨q,rq,qa,qClear,qData⟩ :=
    trim_left_intervals V N compactN ordN apartN (neg_lt_neg ar) endN
  have ab : a < -q := by linarith
  have br : -q ≤ r := by linarith
  refine ⟨a,-q,la,ab,br,fun i hi => ⟨aClear i hi,?_⟩,?_⟩
  · intro hit
    exact qClear i hi (reflection.mpr hit)
  intro i hi
  constructor
  · intro endpoint
    apply Set.disjoint_left.mpr
    intro x hx mem
    rcases endpoint with starts | stops
    · exact Set.disjoint_left.mp ((aData i hi).1 starts) ⟨hx.1,hx.2.trans br⟩ mem
    · have outside : -r ∈ N i := reflection.mpr (by simpa using stops)
      exact Set.disjoint_left.mp ((qData i hi).1 outside)
        ⟨by linarith [hx.2],neg_le_neg hx.1⟩ (reflection.mpr (by simpa using mem))
  · intro noL noR
    refine Set.Subset.antisymm (fun x hx => ⟨⟨la.trans hx.1.1,hx.1.2.trans br⟩,hx.2⟩) ?_
    intro x hx
    have afterLeft : x ∈ Set.Icc a r ∩ I i := ((aData i hi).2 noL).symm ▸ hx
    have reflected : -x ∈ Set.Icc (-r) (-a) ∩ N i :=
      ⟨⟨neg_le_neg afterLeft.1.2,neg_le_neg afterLeft.1.1⟩,reflection.mpr (by simpa using hx.2)⟩
    have noR' : -r ∉ N i := fun hit => noR (by simpa using reflection.mp hit)
    have near : -x ∈ Set.Icc q (-a) ∩ N i := ((qData i hi).2 noR').symm ▸ reflected
    exact ⟨⟨afterLeft.1.1,by linarith [near.1.1]⟩,hx.2⟩

private theorem box_line_section {s : Segment} {Q : Box ℝ} :
    IsCompact ((along s) ⁻¹' boxSet Q) ∧ ((along s) ⁻¹' boxSet Q).OrdConnected := by
  by_cases level : s.level ∈ Set.Icc (crossAxis s Q).lo (crossAxis s Q).hi
  · have eq : (along s) ⁻¹' boxSet Q = Set.Icc (alongAxis s Q).lo (alongAxis s Q).hi := by
      ext x
      exact ⟨fun hx => (along_box_iff.mp hx).1,fun hx => along_box_iff.mpr ⟨hx,level⟩⟩
    rw [eq]
    exact ⟨isCompact_Icc,inferInstance⟩
  · have empty : (along s) ⁻¹' boxSet Q = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun _ hx => level (along_box_iff.mp hx).2)
    rw [empty]
    exact ⟨isCompact_empty,inferInstance⟩

/-- Trim a run where no single shell contains both endpoints. The
new segment has clear endpoints, avoids the old endpoint shells,
and keeps its complete intersection with every other shell. -/
theorem trim_shell_passage {n : ℕ} {R : Fin n → Box ℕ} {V : Family n} {F : Region}
    {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) (s : Segment)
    (different : ∀ i ∈ V, along s s.lo ∈ boxSet (Q i) → along s s.hi ∉ boxSet (Q i)) :
    ∃ t : Segment, t.vertical = s.vertical ∧ t.level = s.level ∧ points t ⊆ points s ∧
      (∀ i ∈ V, along t t.lo ∉ boxSet (Q i) ∧ along t t.hi ∉ boxSet (Q i)) ∧
      ∀ i ∈ V, ((along s s.lo ∈ boxSet (Q i) ∨ along s s.hi ∈ boxSet (Q i)) →
        Disjoint (points t) (boxSet (Q i))) ∧
        (along s s.lo ∉ boxSet (Q i) → along s s.hi ∉ boxSet (Q i) →
          points t ∩ boxSet (Q i) = points s ∩ boxSet (Q i)) := by
  let I (i : Fin n) := (along s) ⁻¹' boxSet (Q i)
  have apart : (V : Set (Fin n)).PairwiseDisjoint I := by
    intro i hi j hj ne
    exact Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp (h.separate hi hj ne) hx hy)
  obtain ⟨a,b,la,ab,br,clear,test⟩ := trim_end_intervals V I
    (fun _ _ => box_line_section.1) (fun _ _ => box_line_section.2) apart s.length_pos different
  let t : Segment := ⟨s.vertical,a,b,s.level,ab⟩
  have same (x : ℝ) : along t x = along s x := rfl
  have sub : points t ⊆ points s := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := on_rod hx
    rw [same]
    exact along_mem.mpr ⟨la.trans hu.1,hu.2.trans br⟩
  refine ⟨t,rfl,rfl,sub,clear,?_⟩
  intro i hi
  constructor
  · intro endpoint
    apply Set.disjoint_left.mpr
    intro x hx hit
    obtain ⟨u,hu,rfl⟩ := on_rod hx
    exact Set.disjoint_left.mp ((test i hi).1 endpoint) hu (show along s u ∈ _ from hit)
  · intro noL noR
    refine Set.Subset.antisymm (fun _ hp => ⟨sub hp.1,hp.2⟩) ?_
    intro x hx
    obtain ⟨u,hu,rfl⟩ := on_rod hx.1
    have member : u ∈ Set.Icc s.lo s.hi ∩ I i := ⟨hu,hx.2⟩
    have inTrim : u ∈ Set.Icc a b ∩ I i := ((test i hi).2 noL noR).symm ▸ member
    refine ⟨?_,hx.2⟩
    rw [← same]
    exact along_mem.mpr inTrim.1

/-- The trimmed run is a certified passage through exactly the old
nonendpoint shells. Shortening cannot create a representative hit. -/
theorem passage_after_trimming {n : ℕ} {R : Fin n → Box ℕ} {V : Family n} {F : Region}
    {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) (b : Fin n → Bool) (T : Family n)
    (s : Segment)
    (different : ∀ i ∈ V, along s s.lo ∈ boxSet (Q i) → along s s.hi ∉ boxSet (Q i))
    (hits : (T.filter fun i => (points s ∩ points (central (Q i) (h.size i) (b i))).Nonempty).card ≤ 1) :
    let U := V.filter fun i => (points s ∩ boxSet (Q i)).Nonempty ∧
      along s s.lo ∉ boxSet (Q i) ∧ along s s.hi ∉ boxSet (Q i)
    ∃ t : Segment, t.vertical = s.vertical ∧ t.level = s.level ∧ points t ⊆ points s ∧
      Passage h b T U t := by
  classical
  intro U
  obtain ⟨t,axis,level,sub,clear,contact⟩ := trim_shell_passage h s different
  have hitsTrim : (T.filter fun i => (points t ∩ points (central (Q i) (h.size i) (b i))).Nonempty).card ≤ 1 := by
    apply le_trans (Finset.card_le_card ?_) hits
    intro i hi
    obtain ⟨inT,p,hp⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨inT,p,sub hp.1,hp.2⟩
  have same : (V.filter fun i => (points t ∩ boxSet (Q i)).Nonempty) = U := by
    ext i
    constructor
    · intro start
      obtain ⟨hi,p,hp⟩ := Finset.mem_filter.mp start
      have no (endpoint : along s s.lo ∈ boxSet (Q i) ∨ along s s.hi ∈ boxSet (Q i)) : False :=
        Set.disjoint_left.mp ((contact i hi).1 endpoint) hp.1 hp.2
      exact Finset.mem_filter.mpr ⟨hi,⟨p,sub hp.1,hp.2⟩,fun hit => no (Or.inl hit),fun hit => no (Or.inr hit)⟩
    · intro keeps
      obtain ⟨hi,hit,noL,noR⟩ := Finset.mem_filter.mp keeps
      refine Finset.mem_filter.mpr ⟨hi,?_⟩
      rwa [((contact i hi).2 noL noR)]
  exact ⟨t,axis,level,sub,same ▸ passage_of_clear_ends h b T t clear hitsTrim⟩

end Lax610153Proofs
