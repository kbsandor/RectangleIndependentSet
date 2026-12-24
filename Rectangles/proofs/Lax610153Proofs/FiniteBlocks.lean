import Lax610153.FiniteBlocks
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Order.Interval.Set.OrderIso
import Lax610153Proofs.FiniteBlockComponentOrder
import Lax610153Proofs.ReturnResidue
import Mathlib.Data.Nat.Find

namespace Lax610153Proofs
open Lax610153.ReturnComponents Lax610153.FiniteBlocks
open scoped Classical

private theorem inverse_component (h : ℝ ≃o ℝ) (u : ℝ) :
    component h.symm u = component h u := by
  ext x
  change (∀ t ∈ Set.Icc (min u x) (max u x), h.symm t ≠ t) ↔ _
  have eq (t : ℝ) : h.symm t = t ↔ h t = t := by
    constructor
    · intro ht
      have e := congrArg h ht
      simpa using e.symm
    · intro ht
      have e := congrArg h.symm ht
      simpa using e.symm
  constructor
  · exact fun m t ht => (not_congr (eq t)).mp (m t ht)
  · exact fun m t ht => (not_congr (eq t)).mpr (m t ht)

/-- Start at the least sample of a moving component and stop at the
first iterate strictly above all of its samples. -/
theorem finite_elementary_intervals (h : ℝ ≃o ℝ) (Z : Finset ℝ)
    {x : ℝ} (hx : x ∈ Z) (moves : h x ≠ x) :
    Nonempty (ElementaryIntervals h Z (component h x)) := by
  classical
  let W := Z.filter (· ∈ component h x)
  have hxW : x ∈ W := Finset.mem_filter.mpr ⟨hx, finite_component_self.mpr moves⟩
  have ne : W.Nonempty := ⟨x, hxW⟩
  let a := W.min' ne
  let z := W.max' ne
  have ha := Finset.mem_filter.mp (Finset.min'_mem W ne)
  have hz := Finset.mem_filter.mp (Finset.max'_mem W ne)
  have ax : component h a = component h x := (finite_component_same ha.2).symm
  have haMove : h a ≠ a := finite_component_self.mp (ax.symm ▸ ha.2)
  let g := if a < h a then h else h.symm
  have dir : g = h ∨ g = h.symm := by
    dsimp [g]
    split <;> simp
  have ga : a < g a := by
    dsimp [g]
    split
    · assumption
    · rename_i hn
      apply h.lt_iff_lt.mp
      simpa using lt_of_le_of_ne (le_of_not_gt hn) haMove
  have gaComp : component g a = component h x := by
    rcases dir with eq | eq <;> rw [eq]
    · exact ax
    · rw [inverse_component, ax]
  let f : ℕ → ℝ := Nat.rec a (fun _ y => g y)
  have first : f 0 = a := rfl
  have step (i : ℕ) : f (i + 1) = g (f i) := rfl
  have grows (i : ℕ) : f i < f (i + 1) := by
    induction i with
    | zero => exact ga
    | succ i ih =>
      rw [step (i + 1), step i]
      exact g.strictMono ih
  have inc : StrictMono f := strictMono_nat_of_lt_succ grows
  have az : a ≤ z := Finset.min'_le W _ (Finset.max'_mem W ne)
  have zcomp : z ∈ component g a := gaComp.symm ▸ hz.2
  have existsAbove : ∃ i : ℕ, z < f i := by
    by_contra hn
    have upper : z ∈ upperBounds (Set.range f) := by
      rintro _ ⟨i, rfl⟩
      exact le_of_not_gt fun lt => hn ⟨i, lt⟩
    have bdd : BddAbove (Set.range f) := ⟨z, upper⟩
    have nonempty : (Set.range f).Nonempty := ⟨a, ⟨0, first⟩⟩
    let u := sSup (Set.range f)
    have au : a ≤ u := le_csSup bdd ⟨0, first⟩
    have uz : u ≤ z := csSup_le nonempty upper
    have gule : g u ≤ u := by
      have eq : g u = sSup (g '' Set.range f) := g.map_csSup' nonempty bdd
      rw [eq]
      apply csSup_le (nonempty.image g)
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [← step i]
      exact le_csSup bdd (Set.mem_range_self (i + 1))
    have ule : u ≤ g u := by
      apply csSup_le nonempty
      rintro _ ⟨i, rfl⟩
      exact (grows i).le.trans (by
        rw [step i]
        exact g.monotone (le_csSup bdd (Set.mem_range_self i)))
    have inside : u ∈ Set.Icc (min a z) (max a z) :=
      ⟨(min_le_left _ _).trans au, uz.trans (le_max_right _ _)⟩
    exact (zcomp u inside) (le_antisymm gule ule)
  obtain ⟨N, top, _⟩ :=
    @Nat.findX (fun i : ℕ => z < f i) (fun _ => Classical.propDecidable _) existsAbove
  have Npos : 0 < N := by
    by_contra! le
    have eq : N = 0 := by omega
    rw [eq, first] at top
    exact top.not_ge az
  have reaches (i : ℕ) : f i ∈ component g a := by
    induction i with
    | zero => exact finite_component_self.mpr ga.ne'
    | succ i ih =>
      rw [step, finite_component_same ih]
      exact finite_component_next (grows i).ne'
  refine ⟨⟨g, dir, a, N, Npos, f, first, step, inc, ?_, ?_, ?_, ?_⟩⟩
  · intro y hy hyC
    have hw : y ∈ W := Finset.mem_filter.mpr ⟨hy, hyC⟩
    have ay : a ≤ y := Finset.min'_le W _ hw
    have yz : y ≤ z := Finset.le_max' W _ hw
    have ey : ∃ k : ℕ, y < f k := ⟨N, yz.trans_lt top⟩
    obtain ⟨k, kup, min⟩ :=
      @Nat.findX (fun i : ℕ => y < f i) (fun _ => Classical.propDecidable _) ey
    have kle : k ≤ N := le_of_not_gt fun lt => min N lt (yz.trans_lt top)
    have kpos : 0 < k := by
      by_contra! le
      have eq : k = 0 := by omega
      rw [eq, first] at kup
      exact kup.not_ge ay
    have eq : k - 1 + 1 = k := by omega
    exact ⟨⟨k - 1, by omega⟩, le_of_not_gt (min (k - 1) (by omega)), by simpa [eq] using kup⟩
  · intro i y hy
    rw [← gaComp]
    exact (finite_component_order g a).out (reaches i.val) (reaches (i.val + 1)) ⟨hy.1, hy.2.le⟩
  · exact ⟨⟨ha.1, ha.2⟩, fun y hy => Finset.min'_le W _ (Finset.mem_filter.mpr hy)⟩
  · intro y hy hyC
    exact (Finset.le_max' W _ (Finset.mem_filter.mpr ⟨hy, hyC⟩)).trans_lt top

/-- Any two sampled coordinates paired by the increasing clock occupy
successive elementary intervals, in the direction of that clock. -/
theorem finite_elementary_next {h : ℝ ≃o ℝ} {Z : Finset ℝ} {C : Set ℝ}
    (L : ElementaryIntervals h Z C) {i j : Fin L.size} {x : ℝ}
    (hx : x ∈ elementary L i) (hy : L.clock x ∈ elementary L j) :
    j.val = i.val + 1 := by
  have lo : L.endpoint (i.val + 1) ≤ L.clock x := by
    rw [L.step i.val]
    exact L.clock.monotone hx.1
  have hi : L.clock x < L.endpoint (i.val + 1 + 1) := by
    rw [L.step (i.val + 1)]
    exact L.clock.strictMono hx.2
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact hy.2.not_ge ((L.increasing.monotone (by omega)).trans lo)
  · exact hi.not_ge ((L.increasing.monotone (by omega)).trans hy.1)

theorem finite_elementary_image {h : ℝ ≃o ℝ} {Z : Finset ℝ} {C : Set ℝ}
    (L : ElementaryIntervals h Z C) (i : ℕ) (hi : i + 1 < L.size) :
    L.clock '' elementary L ⟨i, by omega⟩ = elementary L ⟨i + 1, hi⟩ := by
  change L.clock '' Set.Ico (L.endpoint i) (L.endpoint (i + 1)) =
    Set.Ico (L.endpoint (i + 1)) (L.endpoint (i + 1 + 1))
  rw [L.clock.image_Ico, L.step (i + 1), L.step i]

theorem finite_elementary_order {h : ℝ ≃o ℝ} {Z : Finset ℝ} {C : Set ℝ}
    (L : ElementaryIntervals h Z C) {i j : Fin L.size} {x y : ℝ}
    (hx : x ∈ elementary L i) (hy : y ∈ elementary L j) (xy : x ≤ y) : i.val ≤ j.val := by
  by_contra! bad
  have past : j.val + 1 ≤ i.val := by omega
  exact (hy.2.trans_le (L.increasing.monotone past)).not_ge (hx.1.trans xy)

private theorem finite_elementary_cover {h : ℝ ≃o ℝ} {Z : Finset ℝ} {C : Set ℝ}
    (L : ElementaryIntervals h Z C) {x : ℝ}
    (lo : L.endpoint 0 ≤ x) (hi : x < L.endpoint L.size) :
    ∃ i : Fin L.size, x ∈ elementary L i := by
  let ex : ∃ k : ℕ, x < L.endpoint k := ⟨L.size, hi⟩
  let k := Nat.find ex
  have hk : x < L.endpoint k := Nat.find_spec ex
  have ksize : k ≤ L.size := Nat.find_min' ex hi
  have pos : 0 < k := by
    by_contra! hn
    have eq : k = 0 := by omega
    rw [eq] at hk
    exact hk.not_ge lo
  have eq : k - 1 + 1 = k := by omega
  refine ⟨⟨k - 1, by omega⟩, le_of_not_gt (Nat.find_min ex (m := k - 1) (by change k - 1 < k; omega)), ?_⟩
  change x < L.endpoint (k - 1 + 1)
  rwa [eq]

/-- Taking consecutive elementary intervals gives a single block interval. -/
theorem finite_block_interval {h : ℝ ≃o ℝ} {Z : Finset ℝ} {C : Set ℝ}
    (L : ElementaryIntervals h Z C) {b : ℕ} (r : Fin b) (q : ℤ) :
    (movingBlock L r q).OrdConnected := by
  constructor
  rintro x ⟨i, ri, ix⟩ y ⟨j, rj, jy⟩ z ⟨xz, zy⟩
  have lo : L.endpoint 0 ≤ z :=
    (L.increasing.monotone (Nat.zero_le i.val)).trans (ix.1.trans xz)
  have hi : z < L.endpoint L.size :=
    (zy.trans_lt jy.2).trans_le (L.increasing.monotone j.isLt)
  obtain ⟨k, kz⟩ := finite_elementary_cover L lo hi
  have mono : Monotone (blockIndex r) := by
    intro u v uv
    apply Int.ediv_le_ediv
    · exact_mod_cast (Nat.zero_lt_of_lt r.isLt)
    · exact sub_le_sub_right (by exact_mod_cast uv) _
  have rik := mono (show i.val ≤ k.val from finite_elementary_order L ix kz xz)
  have rkj := mono (show k.val ≤ j.val from finite_elementary_order L kz jy zy)
  exact ⟨k, le_antisymm (rkj.trans_eq rj) (ri.symm.trans_le rik), kz⟩

/-- A block uses at most `b` elementary intervals of its finite list. -/
theorem finite_block_size {h : ℝ ≃o ℝ} {Z : Finset ℝ} {C : Set ℝ}
    (L : ElementaryIntervals h Z C) {b : ℕ} (r : Fin b) (q : ℤ) :
    {i : Fin L.size | blockIndex r i.val = q}.ncard ≤ b := by
  have pos : (0 : ℤ) < b := by exact_mod_cast (Nat.zero_lt_of_lt r.isLt)
  let rem (i : Fin L.size) : Fin b :=
    ⟨(((i.val : ℤ) - r.val) % (b : ℤ)).toNat, by
      have hi := Int.emod_lt_of_pos ((i.val : ℤ) - r.val) pos
      omega⟩
  have inj : Set.InjOn rem {i : Fin L.size | blockIndex r i.val = q} := by
    intro i hi j hj eq
    have e := congrArg Fin.val eq
    change (((i.val : ℤ) - r.val) % (b : ℤ)).toNat =
      (((j.val : ℤ) - r.val) % (b : ℤ)).toNat at e
    have ni := Int.emod_nonneg ((i.val : ℤ) - r.val) pos.ne'
    have nj := Int.emod_nonneg ((j.val : ℤ) - r.val) pos.ne'
    have di := Int.emod_add_mul_ediv ((i.val : ℤ) - r.val) (b : ℤ)
    have dj := Int.emod_add_mul_ediv ((j.val : ℤ) - r.val) (b : ℤ)
    change ((i.val : ℤ) - r.val) / (b : ℤ) = q at hi
    change ((j.val : ℤ) - r.val) / (b : ℤ) = q at hj
    rw [hi] at di
    rw [hj] at dj
    exact Fin.ext (by omega)
  have count := Set.ncard_le_ncard_of_injOn rem
    (t := (Set.univ : Set (Fin b))) (fun _ _ => Set.mem_univ _) inj Set.finite_univ
  simpa using count

/-- Whole blocks of an interval partition form one interval inside
the target. This applies to ordinary gaps as well as moving blocks. -/
theorem whole_block_interval (blockAt : ℝ → Set ℝ) (target : Set ℝ)
    (connected : ∀ z, (blockAt z).OrdConnected)
    (member : ∀ z, z ∈ blockAt z)
    (same : ∀ z x, x ∈ blockAt z → blockAt z = blockAt x)
    (t : target.OrdConnected) : {x | blockAt x ⊆ target}.OrdConnected := by
  constructor
  intro x hx y hy z hz u hu
  rcases lt_or_ge u x with low | above
  · have eq := same z x ((connected z).out hu (member z) ⟨low.le, hz.1⟩)
    exact hx (eq ▸ hu)
  rcases lt_or_ge y u with high | below
  · have eq := same z y ((connected z).out (member z) hu ⟨hz.2, high.le⟩)
    exact hy (eq ▸ hu)
  exact t.out (hx (member x)) (hy (member y)) ⟨above, below⟩

/-- Finite samples include the link endpoints and both coordinates of
every actual return. A single shift cuts at most one part in `b` of the
actual returns, even when some sample coordinates occur repeatedly. -/
theorem finite_block_shift {ι : Type} {b : ℕ} (hb : 0 < b)
    (h : ℝ ≃o ℝ) (Z : Finset ℝ) (A : Finset ι) (time : ι → ℝ)
    (sample : ∀ a ∈ A, time a ∈ Z ∧ h (time a) ∈ Z) :
    Nonempty (Cut h Z A time b) := by
  let lists C (hc : ∃ x ∈ Z, h x ≠ x ∧ component h x = C) :=
    Classical.choice (show Nonempty (ElementaryIntervals h Z C) from by
      obtain ⟨x, hx, m, rfl⟩ := hc
      exact finite_elementary_intervals h Z hx m)
  have pair (a : ι) (ha : a ∈ A) (hm : h (time a) ≠ time a) :
      let L := lists (component h (time a)) ⟨time a, (sample a ha).1, hm, rfl⟩
      ∃ i j : Fin L.size, time a ∈ elementary L i ∧ h (time a) ∈ elementary L j ∧
        (j.val = i.val + 1 ∨ i.val = j.val + 1) := by
    intro L
    obtain ⟨i, hi⟩ := L.samples _ (sample a ha).1 (finite_component_self.mpr hm)
    obtain ⟨j, hj⟩ := L.samples _ (sample a ha).2 (finite_component_next hm)
    refine ⟨i, j, hi, hj, ?_⟩
    rcases L.direction with fw | bw
    · exact Or.inl (finite_elementary_next L hi (by rwa [fw]))
    · have inv : L.clock (h (time a)) = time a := by rw [bw, h.symm_apply_apply]
      exact Or.inr (finite_elementary_next L hj (inv.symm ▸ hi))
  have lower (a : ι) (ha : a ∈ A) (hm : h (time a) ≠ time a) :
      let L := lists (component h (time a)) ⟨time a, (sample a ha).1, hm, rfl⟩
      ∃ k : ℕ, ∃ i j : Fin L.size, time a ∈ elementary L i ∧ h (time a) ∈ elementary L j ∧
        ((i.val = k ∧ j.val = k + 1) ∨ (j.val = k ∧ i.val = k + 1)) := by
    obtain ⟨i, j, hi, hj, fw | bw⟩ := pair a ha hm
    · exact ⟨i.val, i, j, hi, hj, Or.inl ⟨rfl, fw⟩⟩
    · exact ⟨j.val, i, j, hi, hj, Or.inr ⟨rfl, bw⟩⟩
  let index (a : ι) : ℕ :=
    if ha : a ∈ A then
      if hm : h (time a) ≠ time a then (lower a ha hm).choose else 0
    else 0
  obtain ⟨r, hr⟩ := return_loss hb (A.filter (fun a => h (time a) ≠ time a))
    (fun a => (index a : ℤ))
  let cut (a : ι) : Prop := h (time a) ≠ time a ∧
    blockIndex r (index a) ≠ blockIndex r (index a + 1)
  let filtered := @Finset.filter ι cut (fun a => Classical.propDecidable (cut a)) A
  have count : filtered.card ≤
      ((A.filter (fun a => h (time a) ≠ time a)).filter
        (fun a => ((index a : ℤ) - r.val) / (b : ℤ) ≠
          ((index a : ℤ) + 1 - r.val) / (b : ℤ))).card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨inA, move, different⟩ :=
      (@Finset.mem_filter ι cut (fun a => Classical.propDecidable (cut a)) A a).mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inA, move⟩,
      by simpa only [blockIndex, Nat.cast_add, Nat.cast_one] using different⟩
  refine ⟨⟨lists, r, cut, (Nat.mul_le_mul_left b count).trans (hr.trans ?_), ?_⟩⟩
  · exact Finset.card_filter_le _ _
  · intro a ha
    by_cases hm : h (time a) = time a
    · simp [hm, cut]
    · rw [if_neg hm]
      obtain ⟨i, j, hi, hj, order⟩ := (lower a ha hm).choose_spec
      have k : index a = (lower a ha hm).choose := by simp [index, ha, hm]
      refine ⟨⟨time a, (sample a ha).1, hm, rfl⟩, i, j, hi, hj, ?_, ?_⟩
      · rcases order with ⟨l, u⟩ | ⟨l, u⟩
        · exact Or.inl (u.trans (congrArg (· + 1) l.symm))
        · exact Or.inr (u.trans (congrArg (· + 1) l.symm))
      · change (h (time a) ≠ time a ∧ blockIndex r (index a) ≠ blockIndex r (index a + 1)) ↔ _
        rcases order with ⟨l, u⟩ | ⟨l, u⟩ <;> rw [k, l, u]
        · exact ⟨And.right, fun hne => ⟨hm, hne⟩⟩
        · exact ⟨fun hne => hne.2.symm, fun hne => ⟨hm, hne.symm⟩⟩

end Lax610153Proofs
