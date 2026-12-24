import Lax610153.Detours

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.LinkChains Lax610153.Detours

private def closedTrace (x : ℕ → Point) (a b : ℕ) : Region :=
  {p | p = x a ∨ ∃ i, a ≤ i ∧ i < b ∧ p ∈ Set.uIcc (x i) (x (i+1))}

private theorem link_preconnected (p q : Point) : IsPreconnected (Set.uIcc p q) := by
  rw [Set.uIcc_prod_eq]
  exact isPreconnected_Icc.prod isPreconnected_Icc

private theorem trace_last (x : ℕ → Point) {a b : ℕ} (h : a ≤ b) :
    x b ∈ closedTrace x a b := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact Or.inl rfl
  · refine Or.inr ⟨b-1, by omega, by omega, ?_⟩
    have eq : b-1+1 = b := by omega
    rw [eq]
    exact Set.right_mem_uIcc

private theorem trace_preconnected (x : ℕ → Point) {a b : ℕ} (h : a ≤ b) :
    IsPreconnected (closedTrace x a b) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero =>
    have eq : closedTrace x a (a+0) = {x a} := by
      ext p
      change (p = x a ∨ ∃ i, a ≤ i ∧ i < a+0 ∧ _) ↔ p = x a
      constructor
      · rintro (rfl | ⟨i,lo,hi,_⟩)
        · rfl
        · omega
      · exact Or.inl
    rw [eq]
    exact isPreconnected_singleton
  | succ k ih =>
    have eq : closedTrace x a (a+(k+1)) =
        closedTrace x a (a+k) ∪ Set.uIcc (x (a+k)) (x (a+k+1)) := by
      ext p
      change (p = x a ∨ ∃ i, a ≤ i ∧ i < a+(k+1) ∧ _) ↔
        (p = x a ∨ ∃ i, a ≤ i ∧ i < a+k ∧ _) ∨ p ∈ Set.uIcc (x (a+k)) (x (a+k+1))
      constructor
      · rintro (rfl | ⟨i,lo,hi,on⟩)
        · exact Or.inl (Or.inl rfl)
        · by_cases e : i = a+k
          · subst i
            exact Or.inr on
          · exact Or.inl (Or.inr ⟨i,lo,by omega,on⟩)
      · rintro ((rfl | ⟨i,lo,hi,on⟩) | on)
        · exact Or.inl rfl
        · exact Or.inr ⟨i,lo,by omega,on⟩
        · exact Or.inr ⟨a+k,by omega,by omega,on⟩
    rw [eq]
    exact (ih (by omega)).union' ⟨x (a+k), trace_last x (by omega), Set.left_mem_uIcc⟩
      (link_preconnected _ _)

private theorem partial_meet {a b w t : Point} (axis : aligned a b)
    (hw : w ∈ Set.uIcc a b) (left : t ∈ Set.uIcc a w) (right : t ∈ Set.uIcc w b) : t = w := by
  have comp : a ≤ b ∨ b ≤ a := by
    rcases axis with hx | hy
    · rcases le_total a.2 b.2 with h | h
      · exact Or.inl ⟨hx.le,h⟩
      · exact Or.inr ⟨hx.ge,h⟩
    · rcases le_total a.1 b.1 with h | h
      · exact Or.inl ⟨h,hy.le⟩
      · exact Or.inr ⟨h,hy.ge⟩
  rcases comp with le | ge
  · rw [Set.uIcc_of_le le] at hw
    rw [Set.uIcc_of_le hw.1] at left
    rw [Set.uIcc_of_le hw.2] at right
    exact le_antisymm left.2 right.1
  · rw [Set.uIcc_of_ge ge] at hw
    rw [Set.uIcc_of_ge hw.2] at left
    rw [Set.uIcc_of_ge hw.1] at right
    exact le_antisymm right.2 left.1

private theorem split_meet {l : ℕ} {x : ℕ → Point} (simple : simpleChain l x)
    {i : ℕ} (hi : i < l) {w : Point} (axis : aligned (x i) (x (i+1)))
    (hw : w ∈ Set.uIcc (x i) (x (i+1))) {t : Point}
    (left : t ∈ closedTrace x 0 i ∪ Set.uIcc (x i) w)
    (right : t ∈ Set.uIcc w (x (i+1)) ∪ closedTrace x (i+1) l) : t = w := by
  have partL := Set.uIcc_subset_uIcc Set.left_mem_uIcc hw
  have partR := Set.uIcc_subset_uIcc hw Set.right_mem_uIcc
  have L : t ∈ Set.uIcc (x i) w ∨ ∃ j < i, t ∈ Set.uIcc (x j) (x (j+1)) := by
    rcases left with (rfl | ⟨j,_,hj,on⟩) | on
    · by_cases eq : i = 0
      · subst i
        exact Or.inl Set.left_mem_uIcc
      · exact Or.inr ⟨0,by omega,Set.left_mem_uIcc⟩
    · exact Or.inr ⟨j,hj,on⟩
    · exact Or.inl on
  have R : t ∈ Set.uIcc w (x (i+1)) ∨
      ∃ j, i < j ∧ j < l ∧ t ∈ Set.uIcc (x j) (x (j+1)) := by
    rcases right with on | (rfl | ⟨j,lo,hi',on⟩)
    · exact Or.inl on
    · exact Or.inl Set.right_mem_uIcc
    · exact Or.inr ⟨j,by omega,hi',on⟩
  rcases L with onL | ⟨j,hj,onL⟩ <;> rcases R with onR | ⟨k,ik,hk,onR⟩
  · exact partial_meet axis hw onL onR
  · obtain ⟨eq,rfl⟩ := simple.2 i k ik hk t (partL onL) onR
    apply partial_meet axis hw onL
    rw [eq]
    exact Set.right_mem_uIcc
  · obtain ⟨_,rfl⟩ := simple.2 j i hj hi t onL (partR onR)
    exact partial_meet axis hw Set.left_mem_uIcc onR
  · obtain ⟨eq,_⟩ := simple.2 j k (by omega) hk t onL onR
    omega

theorem punctured_arc {A K : Region} {m : ℕ} {p q z : Point}
    (a : arc p q m K) (pA : p ∈ A) (qA : q ∈ A) (old : IsPreconnected (A \ {z})) :
    IsPreconnected ((A ∪ K) \ {z}) := by
  obtain ⟨l,_,x,path,simple,start,finish,rfl⟩ := a
  have reachesBase : ∀ w ∈ (A ∪ insert p (trace l x)) \ {z},
      ∃ U : Region, U ⊆ (A ∪ insert p (trace l x)) \ {z} ∧ w ∈ U ∧
        (U ∩ (A \ {z})).Nonempty ∧ IsPreconnected U := by
    intro w hw
    obtain ⟨inUnion,nz⟩ := hw
    have base : ∀ w ∈ A \ {z}, ∃ U : Region, U ⊆ (A ∪ insert p (trace l x)) \ {z} ∧
        w ∈ U ∧ (U ∩ (A \ {z})).Nonempty ∧ IsPreconnected U :=
      fun w inA => ⟨A \ {z}, fun _ h => ⟨Or.inl h.1,h.2⟩,inA,⟨w,inA,inA⟩,old⟩
    rcases inUnion with inA | (rfl | ⟨i,hi,on⟩)
    · exact base _ ⟨inA,nz⟩
    · exact base _ ⟨pA,nz⟩
    have addFull : ∀ j < l, Set.uIcc (x j) (x (j+1)) ⊆ insert p (trace l x) :=
      fun j hj t inL => Or.inr ⟨j,hj,inL⟩
    let L : Region := closedTrace x 0 i ∪ Set.uIcc (x i) w
    let R : Region := Set.uIcc w (x (i+1)) ∪ closedTrace x (i+1) l
    have subL : L ⊆ insert p (trace l x) := by
      rintro t ((rfl | ⟨j,_,hj,inL⟩) | inL)
      · exact Or.inl start
      · exact addFull j (hj.trans hi) inL
      · exact addFull i hi (Set.uIcc_subset_uIcc Set.left_mem_uIcc on inL)
    have subR : R ⊆ insert p (trace l x) := by
      rintro t (inR | (rfl | ⟨j,_,hj,inR⟩))
      · exact addFull i hi (Set.uIcc_subset_uIcc on Set.right_mem_uIcc inR)
      · exact addFull i hi Set.right_mem_uIcc
      · exact addFull j hj inR
    by_cases zL : z ∈ L
    · have zR : z ∉ R := fun h => nz (Set.mem_singleton_iff.mpr
        (split_meet simple hi (path i hi).1 on zL h).symm)
      have qR : q ∈ R := Or.inr (finish ▸ trace_last x (Nat.succ_le_of_lt hi))
      refine ⟨R,fun t ht => ⟨Or.inr (subR ht),fun eq => zR ((Set.mem_singleton_iff.mp eq) ▸ ht)⟩,
        Or.inl Set.left_mem_uIcc,⟨q,qR,qA,?_⟩,?_⟩
      · intro eq
        exact zR ((Set.mem_singleton_iff.mp eq) ▸ qR)
      · exact (link_preconnected _ _).union' ⟨x (i+1),Set.right_mem_uIcc,Or.inl rfl⟩
          (trace_preconnected x (Nat.succ_le_of_lt hi))
    · have pL : p ∈ L := Or.inl (Or.inl start.symm)
      refine ⟨L,fun t ht => ⟨Or.inr (subL ht),fun eq => zL ((Set.mem_singleton_iff.mp eq) ▸ ht)⟩,
        Or.inr Set.right_mem_uIcc,⟨p,pL,pA,?_⟩,?_⟩
      · intro eq
        exact zL ((Set.mem_singleton_iff.mp eq) ▸ pL)
      · exact (trace_preconnected x (Nat.zero_le i)).union'
          ⟨x i,trace_last x (Nat.zero_le i),Set.left_mem_uIcc⟩ (link_preconnected _ _)
  by_cases nonempty : (A \ {z}).Nonempty
  · obtain ⟨b,hb⟩ := nonempty
    apply isPreconnected_of_forall b
    intro w hw
    obtain ⟨U,sub,inU,meet,conn⟩ := reachesBase w hw
    refine ⟨U ∪ (A \ {z}), ?_, Or.inr hb, Or.inl inU, conn.union' meet old⟩
    exact Set.union_subset sub (fun _ h => ⟨Or.inl h.1,h.2⟩)
  · have empty : (A ∪ insert p (trace l x)) \ {z} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨_,_,_,⟨v,_,hv⟩,_⟩ := reachesBase w hw
      exact nonempty ⟨v,hv⟩
    rw [empty]
    exact isPreconnected_empty

theorem punctured_disk {P : Region} (disk : IsDisk P) (z : Point) :
    IsPreconnected (frontier P \ {z}) := by
  obtain ⟨_,γ,cont,wrap,inj,image⟩ := disk
  by_cases hit : z ∈ frontier P
  · obtain ⟨u,hu,eq⟩ := image.symm ▸ hit
    have found : ∃ t ∈ Set.Ico (0 : ℝ) 1, γ t = z := by
      by_cases hu1 : u = 1
      · exact ⟨0,⟨le_rfl,zero_lt_one⟩,wrap.trans (hu1 ▸ eq)⟩
      · exact ⟨u,⟨hu.1,lt_of_le_of_ne hu.2 hu1⟩,eq⟩
    obtain ⟨t,ht,eq⟩ := found
    have unique : ∀ u ∈ Set.Ico (0 : ℝ) 1, γ u = z → u = t :=
      fun _ hu he => inj hu ht (he.trans eq.symm)
    by_cases t0 : t = 0
    · subst t
      have exactImage : frontier P \ {z} = γ '' Set.Ioo 0 1 := by
        rw [← image]
        ext y
        constructor
        · rintro ⟨⟨u,hu,rfl⟩,hy⟩
          refine ⟨u,⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩,rfl⟩
          · intro h
            exact hy (Set.mem_singleton_iff.mpr (h.symm ▸ eq))
          · intro h
            exact hy (Set.mem_singleton_iff.mpr (h.symm ▸ wrap.symm.trans eq))
        · rintro ⟨u,hu,rfl⟩
          refine ⟨⟨u,⟨hu.1.le,hu.2.le⟩,rfl⟩,?_⟩
          intro he
          exact hu.1.ne' (unique u ⟨hu.1.le,hu.2⟩ (Set.mem_singleton_iff.mp he))
      rw [exactImage]
      exact isPreconnected_Ioo.image γ (cont.mono fun _ h => ⟨h.1.le,h.2.le⟩)
    · have tpos : 0 < t := lt_of_le_of_ne ht.1 (fun e => t0 e.symm)
      have startNe : γ 0 ≠ z := fun e => t0 (unique 0 ⟨le_rfl,zero_lt_one⟩ e).symm
      have exactImage : frontier P \ {z} =
          (γ '' Set.Ico 0 t) ∪ (γ '' Set.Ioc t 1) := by
        rw [← image]
        ext y
        constructor
        · rintro ⟨⟨u,hu,rfl⟩,hy⟩
          rcases lt_trichotomy u t with h | rfl | h
          · exact Or.inl ⟨u,⟨hu.1,h⟩,rfl⟩
          · exact (hy (Set.mem_singleton_iff.mpr eq)).elim
          · exact Or.inr ⟨u,⟨h,hu.2⟩,rfl⟩
        · rintro (⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
          · refine ⟨⟨u,⟨hu.1,(hu.2.trans ht.2).le⟩,rfl⟩,?_⟩
            intro he
            exact hu.2.ne (unique u ⟨hu.1,hu.2.trans ht.2⟩ (Set.mem_singleton_iff.mp he))
          · refine ⟨⟨u,⟨ht.1.trans hu.1.le,hu.2⟩,rfl⟩,?_⟩
            intro he
            by_cases hu1 : u = 1
            · exact startNe (wrap.trans (hu1 ▸ Set.mem_singleton_iff.mp he))
            · exact hu.1.ne' (unique u ⟨ht.1.trans hu.1.le,lt_of_le_of_ne hu.2 hu1⟩
                (Set.mem_singleton_iff.mp he))
      rw [exactImage]
      exact (isPreconnected_Ico.image γ (cont.mono fun _ h => ⟨h.1,(h.2.trans ht.2).le⟩)).union'
        ⟨γ 0,⟨0,⟨le_rfl,tpos⟩,rfl⟩,⟨1,⟨ht.2,le_rfl⟩,wrap.symm⟩⟩
        (isPreconnected_Ioc.image γ (cont.mono fun _ h => ⟨ht.1.trans h.1.le,h.2⟩))
  · have eq : frontier P \ {z} = frontier P := by
      ext p
      exact ⟨fun h => h.1, fun hp => ⟨hp,fun h => hit ((Set.mem_singleton_iff.mp h) ▸ hp)⟩⟩
    rw [eq,← image]
    exact isPreconnected_Icc.image γ cont

end Lax610153Proofs
