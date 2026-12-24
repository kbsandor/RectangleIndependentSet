import Lax610153Proofs.FreeBands

namespace Lax610153Proofs
open Lax610153.Ranking Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Panels
open scoped Classical

private theorem marker_level {ι : Type} (V : Finset ι) {I : ι → Set ℝ}
    (apart : (V : Set ι).PairwiseDisjoint I) (c : ℝ) :
    ∃ J : Finset ι, J.card ≤ 1 ∧ ∀ i ∈ V, i ∉ J → c ∉ I i := by
  let J := V.filter (fun i => c ∈ I i)
  refine ⟨J, Finset.card_le_one.mpr ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨iv, ic⟩ := Finset.mem_filter.mp hi
    obtain ⟨jv, jc⟩ := Finset.mem_filter.mp hj
    by_contra ne
    exact Set.disjoint_left.mp (apart iv jv ne) ic jc
  · exact fun i hi out hit => out (Finset.mem_filter.mpr ⟨hi,hit⟩)

private theorem marker_interval {l u a b p : ℝ}
    (hit : p ∈ Set.Icc l u) (inside : p ∈ Set.Icc a b)
    (left : a ∉ Set.Icc l u) (right : b ∉ Set.Icc l u) :
    Set.Icc l u ⊆ Set.Ioo a b := by
  have lo : a < l := lt_of_not_ge fun h => left ⟨h, inside.1.trans hit.2⟩
  have hi : u < b := lt_of_not_ge fun h => right ⟨hit.1.trans inside.2,h⟩
  exact fun _ hz => ⟨lo.trans_le hz.1,hz.2.trans_lt hi⟩

private theorem marker_box {ι : Type} (V : Finset ι) (H : ι → Box ℝ)
    (hx : (V : Set ι).PairwiseDisjoint (fun i => Set.Icc (H i).x.lo (H i).x.hi))
    (hy : (V : Set ι).PairwiseDisjoint (fun i => Set.Icc (H i).y.lo (H i).y.hi))
    (R : Cell) :
    ∃ E : Finset ι, E.card ≤ 4 ∧ ∀ i ∈ V, i ∉ E →
      boxSet (H i) ⊆ interior (boxSet R) ∨ Disjoint (boxSet (H i)) (boxSet R) := by
  obtain ⟨L, nL, goodL⟩ := marker_level V hx R.x.lo
  obtain ⟨R', nR, goodR⟩ := marker_level V hx R.x.hi
  obtain ⟨B, nB, goodB⟩ := marker_level V hy R.y.lo
  obtain ⟨T, nT, goodT⟩ := marker_level V hy R.y.hi
  refine ⟨(L ∪ R') ∪ (B ∪ T), ?_, ?_⟩
  · have x := Finset.card_union_le L R'
    have y := Finset.card_union_le B T
    have all := Finset.card_union_le (L ∪ R') (B ∪ T)
    omega
  intro i hi out
  by_cases apart : Disjoint (boxSet (H i)) (boxSet R)
  · exact Or.inr apart
  obtain ⟨p,hp,hq⟩ := Set.not_disjoint_iff.mp apart
  have notL (h : i ∈ L) : False :=
    out (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl h))))
  have notR (h : i ∈ R') : False :=
    out (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr h))))
  have notB (h : i ∈ B) : False :=
    out (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl h))))
  have notT (h : i ∈ T) : False :=
    out (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr h))))
  have x := marker_interval hp.1 hq.1 (goodL i hi notL) (goodR i hi notR)
  have y := marker_interval hp.2 hq.2 (goodB i hi notB) (goodT i hi notT)
  left
  rw [boxSet, boxSet, interior_prod_eq, interior_Icc, interior_Icc]
  exact fun _ hz => ⟨x hz.1,y hz.2⟩

/-- At most one marker can meet each supporting line of a defining box.
Every other marker lies entirely inside the union or misses it entirely. -/
theorem marker_frontier {ι : Type} (V : Finset ι) (H : ι → Box ℝ)
    (hx : (V : Set ι).PairwiseDisjoint (fun i => Set.Icc (H i).x.lo (H i).x.hi))
    (hy : (V : Set ι).PairwiseDisjoint (fun i => Set.Icc (H i).y.lo (H i).y.hi))
    (F : Set Cell) (fin : F.Finite) :
    ∃ E : Finset ι, E.card ≤ 4 * F.ncard ∧ ∀ i ∈ V, i ∉ E →
      boxSet (H i) ⊆ interior (area F) ∨ Disjoint (boxSet (H i)) (area F) := by
  let safe (R : Cell) (i : ι) := i ∈ V →
    boxSet (H i) ⊆ interior (boxSet R) ∨ Disjoint (boxSet (H i)) (boxSet R)
  obtain ⟨E,count,good⟩ := collect_fixed fin.toFinset 4 safe
    (fun R _ => by
      obtain ⟨E, count, good⟩ := marker_box V H hx hy R
      exact ⟨E, count, fun i out hi => good i hi out⟩)
  refine ⟨E, ?_, ?_⟩
  · rwa [Set.ncard_eq_toFinset_card F fin, Nat.mul_comm]
  intro i hi out
  by_cases apart : Disjoint (boxSet (H i)) (area F)
  · exact Or.inr apart
  obtain ⟨p,hp,hit⟩ := Set.not_disjoint_iff.mp apart
  obtain ⟨R,hR,hq⟩ := Set.mem_iUnion₂.mp hit
  rcases good i out R (fin.mem_toFinset.mpr hR) hi with inside | no
  · exact Or.inl (inside.trans (interior_mono fun _ h => Set.mem_iUnion₂.mpr ⟨R,hR,h⟩))
  · exact (Set.disjoint_left.mp no hp hq).elim

end Lax610153Proofs
