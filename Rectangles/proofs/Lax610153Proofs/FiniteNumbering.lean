import Lax610153Proofs.ReturnBlocks
import Lax610153Proofs.FiniteBlocks

namespace Lax610153Proofs
open Lax610153.Returns Lax610153.FiniteBlocks
open scoped Classical

private def iterClock (g : ℝ ≃o ℝ) : ℕ → ℝ ≃o ℝ
  | 0 => OrderIso.refl ℝ
  | i+1 => (iterClock g i).trans g

private theorem endpoints_iter {h : ℝ ≃o ℝ} {Z : Finset ℝ} {C : Set ℝ}
    (L : ElementaryIntervals h Z C) (i : ℕ) :
    iterClock L.clock i L.start = L.endpoint i := by
  induction i with
  | zero => exact L.first.symm
  | succ i ih =>
    change L.clock (iterClock L.clock i L.start) = _
    rw [ih, L.step]

private theorem sample_left_origin {h : ℝ ≃o ℝ} {Z : Finset ℝ} {C : Set ℝ}
    (L : ElementaryIntervals h Z C) (lower : ℝ) (lt : lower < L.start) :
    ∃ u ∈ Set.Ioo lower L.start, ∀ x ∈ Z, ∀ i : Fin L.size, x ∈ elementary L i →
      x ∈ Set.Ioc (iterClock L.clock i.val u) (iterClock L.clock (i.val+1) u) := by
  let constraint (p : ℝ × Fin L.size) :=
    if p.1 ∈ elementary L p.2 then (iterClock L.clock (p.2.val+1)).symm p.1 else lower
  let S := insert lower ((Z ×ˢ (Finset.univ : Finset (Fin L.size))).image constraint)
  have low (y : ℝ) (hy : y ∈ S) : y < L.start := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact lt
    obtain ⟨⟨x,i⟩,_,rfl⟩ := Finset.mem_image.mp hy
    by_cases hx : x ∈ elementary L i
    · simp only [constraint,if_pos hx]
      apply (iterClock L.clock (i.val+1)).lt_iff_lt.mp
      rw [OrderIso.apply_symm_apply, endpoints_iter]
      exact hx.2
    · simpa only [constraint,if_neg hx] using lt
  have nonempty : S.Nonempty := ⟨lower,Finset.mem_insert_self _ _⟩
  obtain ⟨u, start, finish⟩ := exists_between (low _ (Finset.max'_mem S nonempty))
  refine ⟨u, ⟨(Finset.le_max' S _ (Finset.mem_insert_self _ _)).trans_lt start,finish⟩,?_⟩
  intro x hx i hi
  constructor
  · exact ((iterClock L.clock i.val).strictMono finish).trans_le
      ((endpoints_iter L i.val).symm ▸ hi.1)
  · have mem : constraint (x,i) ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩))
    have a := (Finset.le_max' S _ mem).trans start.le
    simp only [constraint,if_pos hi] at a
    have b := (iterClock L.clock (i.val+1)).monotone a
    simpa only [OrderIso.apply_symm_apply] using b

private theorem orbit_shift {h : ℝ ≃o ℝ} {u v : ℝ} {I : ℤ → Set ℝ}
    (O : Orbit h u I) (vIn : v ∈ component h u) (d : ℤ)
    (ends : ∃ f : ℤ → ℝ, f d = v ∧ (∀ i, f (i+1) = h (f i)) ∧
      ((StrictMono f ∧ ∀ i, I i = Set.Ico (f i) (f (i+1))) ∨
       (StrictAnti f ∧ ∀ i, I i = Set.Ioc (f (i+1)) (f i)))) :
    Orbit h v (fun i => I (i+d)) := by
  refine ⟨fun i => O.intervals _, fun i j ne => O.apart _ _ (by omega), ?_, ?_, ?_⟩
  · intro x
    rw [← component_same vIn, O.whole]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i-d, by simpa using hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i+d, hi⟩
  · intro i
    simpa only [show (i+1)+d = (i+d)+1 by omega] using O.next (i+d)
  · obtain ⟨f, first, step, shape⟩ := ends
    refine ⟨fun i => f (i+d), by simpa using first, ?_, ?_⟩
    · intro i
      change f ((i+1)+d) = h (f (i+d))
      rw [show (i+1)+d = (i+d)+1 by omega, step]
    · rcases shape with ⟨inc, bounds⟩ | ⟨dec, bounds⟩
      · refine Or.inl ⟨fun a b lt => inc (by omega), fun i => ?_⟩
        change I (i+d) = Set.Ico (f (i+d)) (f ((i+1)+d))
        rw [show (i+1)+d = (i+d)+1 by omega]
        exact bounds (i+d)
      · refine Or.inr ⟨fun a b lt => dec (by omega), fun i => ?_⟩
        change I (i+d) = Set.Ioc (f ((i+1)+d)) (f (i+d))
        rw [show (i+1)+d = (i+d)+1 by omega]
        exact bounds (i+d)

private theorem reflected_quotient {b : ℤ} (pos : 0 < b) (a : ℤ) :
    (-a-1) / b = -(a / b)-1 := by
  have bounds := (Int.ediv_eq_iff_of_pos pos).mp (rfl : a / b = a / b)
  apply (Int.ediv_eq_iff_of_pos pos).mpr
  rcases bounds with ⟨lo, hi⟩
  constructor <;> simp only [Int.sub_mul, Int.neg_mul, Int.one_mul] <;> omega

private theorem finite_orbit {h : ℝ ≃o ℝ} {Z : Finset ℝ} {z : ℝ}
    (L : ElementaryIntervals h Z (component h z)) {b : ℕ} (r : Fin b) :
    ∃ v ∈ component h z, ∃ I, Orbit h v I ∧
      ∃ backwards : Bool, ∀ x ∈ Z, ∀ i : Fin L.size, x ∈ elementary L i →
        x ∈ I (if backwards then (r.val : ℤ) - i.val - 1 else (i.val : ℤ) - r.val) := by
  have member : L.start ∈ component h z := L.leftmost.1.2
  rcases L.direction with fw | bw
  · have moves : L.start < h L.start := by
      have lt := L.increasing (show 0 < 1 by decide)
      rwa [L.step 0,L.first,fw] at lt
    obtain ⟨I,O⟩ := moving_intervals h L.start moves.ne'
    obtain ⟨f,hf,step,shape⟩ := O.ends
    have increasing : StrictMono f ∧ ∀ i, I i = Set.Ico (f i) (f (i+1)) := by
      rcases shape with good | ⟨anti,_⟩
      · exact good
      · have bad := anti (show (0:ℤ) < 1 by decide)
        rw [show (1:ℤ) = 0+1 by decide,step,hf] at bad
        exact (moves.not_gt bad).elim
    have iterate (i : ℕ) : L.endpoint i = f i := by
      induction i with
      | zero => exact L.first.trans hf.symm
      | succ i ih =>
        rw [L.step,fw,ih,Int.natCast_succ,step]
    let d : ℤ := r.val
    have vIn : f d ∈ component h L.start := (O.whole _).mpr
      ⟨d,by rw [increasing.2]; exact ⟨le_rfl,increasing.1 (by omega)⟩⟩
    refine ⟨f d, (component_same member).symm ▸ vIn, _, orbit_shift O vIn d
      ⟨f,rfl,step,Or.inl increasing⟩, false, ?_⟩
    intro x hx i hi
    change x ∈ I ((i.val : ℤ) - r.val + d)
    rw [show (i.val : ℤ) - r.val + d = i.val by simp [d], increasing.2]
    exact ⟨(iterate i.val) ▸ hi.1, by simpa only [iterate, Nat.cast_add, Nat.cast_one] using hi.2⟩
  · have moves : h L.start < L.start := by
      have lt := L.increasing (show 0 < 1 by decide)
      rw [L.step 0,L.first,bw] at lt
      simpa only [h.apply_symm_apply] using h.strictMono lt
    obtain ⟨u,hu,slots⟩ := sample_left_origin L (h L.start) moves
    have uIn : u ∈ component h L.start :=
      (component_order h L.start).out (component_next moves.ne) (component_self.mpr moves.ne) ⟨hu.1.le,hu.2.le⟩
    have umoves : h u < u := (h.strictMono hu.2).trans hu.1
    obtain ⟨I,O⟩ := moving_intervals h u umoves.ne
    obtain ⟨f,hf,step,shape⟩ := O.ends
    have decreasing : StrictAnti f ∧ ∀ i, I i = Set.Ioc (f (i+1)) (f i) := by
      rcases shape with ⟨inc,_⟩ | good
      · have bad := inc (show (0:ℤ) < 1 by decide)
        rw [show (1:ℤ) = 0+1 by decide,step,hf] at bad
        exact (umoves.not_gt bad).elim
      · exact good
    have iterate (i : ℕ) : iterClock L.clock i u = f (-(i : ℤ)) := by
      induction i with
      | zero => exact hf.symm
      | succ i ih =>
        change L.clock (iterClock L.clock i u) = _
        rw [ih,bw,Int.natCast_succ]
        apply h.injective
        rw [h.apply_symm_apply,←step,show -((i : ℤ)+1)+1 = -(i : ℤ) by omega]
    let d : ℤ := -(r.val : ℤ)
    have vIn : f d ∈ component h u := (O.whole _).mpr
      ⟨d,by rw [decreasing.2]; exact ⟨decreasing.1 (by omega),le_rfl⟩⟩
    have vC : f d ∈ component h z :=
      (component_same member).symm ▸ ((component_same uIn).symm ▸ vIn)
    refine ⟨f d,vC,_,orbit_shift O vIn d ⟨f,rfl,step,Or.inr decreasing⟩,true,?_⟩
    intro x hx i hi
    change x ∈ I ((r.val : ℤ) - i.val - 1 + d)
    rw [show (r.val : ℤ) - i.val - 1 + d = -(i.val : ℤ)-1 by dsimp [d]; omega,
      decreasing.2, show -(i.val : ℤ)-1+1 = -(i.val : ℤ) by omega]
    simpa only [iterate,Nat.cast_add,Nat.cast_one, neg_add_rev,
      show ∀ k : ℤ, -1 + -k = -k-1 by intro k; omega] using slots x hx i hi

private structure NumberedComponent {ι : Type} {h : ℝ ≃o ℝ} {Z : Finset ℝ}
    {A : Finset ι} {time : ι → ℝ} {b : ℕ} (cut : Cut h Z A time b) (C : Set ℝ) where
  origin : ℝ
  originIn : origin ∈ C
  intervals : ℤ → Set ℝ
  orbit : Orbit h origin intervals
  backwards : Bool
  sample : ∀ hc : ∃ x ∈ Z, h x ≠ x ∧ component h x = C,
    ∀ x ∈ Z, ∀ i : Fin (cut.lists C hc).size, x ∈ elementary (cut.lists C hc) i →
      x ∈ intervals (if backwards then (cut.shift.val : ℤ) - i.val - 1
        else (i.val : ℤ) - cut.shift.val)

private theorem numbered_component {ι : Type} {h : ℝ ≃o ℝ} {Z : Finset ℝ}
    {A : Finset ι} {time : ι → ℝ} {b : ℕ} (cut : Cut h Z A time b) (C : Set ℝ)
    (moving : ∃ x, h x ≠ x ∧ component h x = C) : Nonempty (NumberedComponent cut C) := by
  by_cases hc : ∃ x ∈ Z, h x ≠ x ∧ component h x = C
  · obtain ⟨z,hz,m,rfl⟩ := hc
    obtain ⟨v,hv,I,O,back,compat⟩ :=
      finite_orbit (cut.lists (component h z) ⟨z,hz,m,rfl⟩) cut.shift
    exact ⟨⟨v,hv,I,O,back,fun _ => compat⟩⟩
  · obtain ⟨x,m,rfl⟩ := moving
    obtain ⟨I,O⟩ := moving_intervals h x m
    exact ⟨⟨x,component_self.mpr m,I,O,false,fun test => (hc test).elim⟩⟩

/-- Extend the finite return cut to the legacy cycle chart. On all sampled
actual pairs the global block makes exactly the same keep/drop decision. -/
theorem finite_cut_numbering {ι : Type} {h : ℝ ≃o ℝ} {Z : Finset ℝ}
    {A : Finset ι} {time : ι → ℝ} {b : ℕ} (cut : Cut h Z A time b)
    (sample : ∀ a ∈ A, time a ∈ Z ∧ h (time a) ∈ Z) :
    ∃ n : ℝ → ℤ, Numbering h n ∧
      ∃ r : Fin b, ∀ a ∈ A,
        (h (time a) ∉ block h n b r (time a) ↔ cut.drops a) := by
  classical
  let chart (C : Set ℝ) (hm : ∃ x, h x ≠ x ∧ component h x = C) :=
    Classical.choice (numbered_component cut C hm)
  let localChart (x : ℝ) (m : h x ≠ x) := chart (component h x) ⟨x,m,rfl⟩
  have chartEq (C D : Set ℝ) (eq : C = D) (hc : ∃ x, h x ≠ x ∧ component h x = C)
      (hd : ∃ x, h x ≠ x ∧ component h x = D) :
      (chart C hc).intervals = (chart D hd).intervals := by
    subst D
    rfl
  have ind (x : ℝ) (m : h x ≠ x) : ∃ j : ℤ, x ∈ (localChart x m).intervals j := by
    let P := localChart x m
    apply (P.orbit.whole x).mp
    rw [← component_same P.originIn]
    exact component_self.mpr m
  choose! n mem using ind
  have key (x : ℝ) (m : h x ≠ x) (y : ℝ) (inside : y ∈ component h x) (j : ℤ) :
      y ∈ (localChart x m).intervals j ↔ n y = j := by
    have eq := component_same inside
    have ym : h y ≠ y := component_self.mp (eq ▸ inside)
    have belongs := mem y ym
    have charts := chartEq _ _ eq ⟨x,m,rfl⟩ ⟨y,ym,rfl⟩
    change (localChart x m).intervals = (localChart y ym).intervals at charts
    rw [← charts] at belongs
    exact ⟨fun other => by
      by_contra ne
      exact Set.disjoint_left.mp ((localChart x m).orbit.apart _ _ ne) belongs other,
      fun eq => eq ▸ belongs⟩
  have numbering : Numbering h n := by
    refine ⟨?_,fun x m => ⟨_,(localChart x m).originIn,_,(localChart x m).orbit,key x m⟩⟩
    intro x m
    apply (key x m _ (component_next m) _).mp
    rw [← (localChart x m).orbit.next]
    exact Set.mem_image_of_mem _ (mem x m)
  let r : Fin b := ⟨0,Nat.zero_lt_of_lt cut.shift.isLt⟩
  refine ⟨n,numbering,r,?_⟩
  intro a ha
  let x := time a
  have test := cut.test a ha
  change (h x ∉ block h n b r x ↔ cut.drops a)
  by_cases fix : h x = x
  · have keep : ¬cut.drops a := by
      change (if h x = x then ¬cut.drops a else _) at test
      rwa [if_pos fix] at test
    simp [block,fix,keep]
  · change (if h x = x then _ else _) at test
    rw [if_neg fix] at test
    obtain ⟨hc,i,j,ix,jx,_,drop⟩ := test
    let P := localChart x fix
    have xcode := (key x fix x (component_self.mpr fix) _).mp
      (P.sample hc x (sample a ha).1 i ix)
    have ycode := (key x fix (h x) (component_next fix) _).mp
      (P.sample hc (h x) (sample a ha).2 j jx)
    have pos : 0 < (b : ℤ) := by exact_mod_cast (Nat.zero_lt_of_lt cut.shift.isLt)
    rw [block,if_neg fix]
    simp only [Set.mem_ofPred_eq,component_next fix,true_and]
    rw [xcode,ycode]
    change (¬ ((if P.backwards then (cut.shift.val : ℤ) - j.val - 1
        else (j.val : ℤ) - cut.shift.val) - 0) / (b : ℤ) =
      ((if P.backwards then (cut.shift.val : ℤ) - i.val - 1
        else (i.val : ℤ) - cut.shift.val) - 0) / (b : ℤ)) ↔ _
    rw [drop]
    cases P.backwards <;> simp only [if_false,if_true,Bool.false_eq_true,sub_zero]
    · exact ne_comm
    · rw [show (cut.shift.val : ℤ) - j.val - 1 = -((j.val : ℤ) - cut.shift.val)-1 by omega,
          show (cut.shift.val : ℤ) - i.val - 1 = -((i.val : ℤ) - cut.shift.val)-1 by omega,
          reflected_quotient pos,reflected_quotient pos]
      unfold blockIndex
      omega

end Lax610153Proofs
