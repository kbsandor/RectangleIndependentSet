import Lax610153.PlaneNet
import Lax610153Proofs.OrderCycle
import Lax610153Proofs.GridFrontier
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Algebra.MulAction

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.CellGrid Lax610153.PlaneNet
open scoped Classical

private def step (d : Bool) (p : Site) : Site := if d then north p else east p

private theorem unit_normal {p q : Site} (adj : neighbor p q) :
    ∃ (a : Site) (d : Bool),
      (p = a ∧ q = step d a) ∨ (q = a ∧ p = step d a) := by
  rcases adj with h | h | h | h
  · exact ⟨p,false,Or.inl ⟨rfl,h.symm⟩⟩
  · exact ⟨p,true,Or.inl ⟨rfl,h.symm⟩⟩
  · exact ⟨q,false,Or.inr ⟨rfl,h.symm⟩⟩
  · exact ⟨q,true,Or.inr ⟨rfl,h.symm⟩⟩

private theorem node_injective {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    Function.Injective (node f g) :=
  fun _ _ h => Prod.ext (hf.injective (congrArg Prod.fst h)) (hg.injective (congrArg Prod.snd h))

private theorem step_ne (d : Bool) (p : Site) : p ≠ step d p := by
  cases d
  · intro eq
    have h := congrArg Prod.fst eq
    change p.1 = p.1+1 at h
    omega
  · intro eq
    have h := congrArg Prod.snd eq
    change p.2 = p.2+1 at h
    omega

private theorem unit_edge_nodes {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (d : Bool) {p z : Site} (hit : node f g z ∈ Set.uIcc (node f g p) (node f g (step d p))) :
    z = p ∨ z = step d p := by
  cases d
  · change node f g z ∈ Set.uIcc (node f g p) (node f g (east p)) at hit
    rw [horizontal_edge_eq hf] at hit
    have y : z.2 = p.2 := hg.injective (Set.mem_singleton_iff.mp hit.2)
    have lo : p.1 ≤ z.1 := hf.le_iff_le.mp hit.1.1
    have hi : z.1 ≤ p.1+1 := hf.le_iff_le.mp hit.1.2
    by_cases eq : z.1 = p.1
    · exact Or.inl (Prod.ext eq y)
    · exact Or.inr (Prod.ext (by change z.1 = p.1+1; omega) y)
  · change node f g z ∈ Set.uIcc (node f g p) (node f g (north p)) at hit
    rw [vertical_edge_eq hg] at hit
    have x : z.1 = p.1 := hf.injective (Set.mem_singleton_iff.mp hit.1)
    have lo : p.2 ≤ z.2 := hg.le_iff_le.mp hit.2.1
    have hi : z.2 ≤ p.2+1 := hg.le_iff_le.mp hit.2.2
    by_cases eq : z.2 = p.2
    · exact Or.inl (Prod.ext x eq)
    · exact Or.inr (Prod.ext x (by change z.2 = p.2+1; omega))

private theorem cell_index {f : ℤ → ℝ} (hf : StrictMono f) {i j : ℤ} {x : ℝ}
    (hi : x ∈ Set.Ioo (f i) (f (i+1))) (hj : x ∈ Set.Icc (f j) (f (j+1))) : i = j := by
  rcases lt_trichotomy i j with ij | eq | ji
  · exact (hi.2.not_ge ((hf.monotone (show i+1 ≤ j by omega)).trans hj.1)).elim
  · exact eq
  · exact (hi.1.not_ge (hj.2.trans (hf.monotone (show j+1 ≤ i by omega)))).elim

private theorem unit_intersection {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (d e : Bool) {p q : Site} {z : Point}
    (hp : z ∈ Set.uIcc (node f g p) (node f g (step d p)))
    (hq : z ∈ Set.uIcc (node f g q) (node f g (step e q))) :
    (∃ a, z = node f g a) ∨ (p = q ∧ d = e) := by
  by_cases vertex : ∃ a, z = node f g a
  · exact Or.inl vertex
  right
  cases d <;> cases e
  · change z ∈ Set.uIcc (node f g p) (node f g (east p)) at hp
    change z ∈ Set.uIcc (node f g q) (node f g (east q)) at hq
    rw [horizontal_edge_eq hf] at hp hq
    have pY := Set.mem_singleton_iff.mp hp.2
    have qY := Set.mem_singleton_iff.mp hq.2
    have loose (i : ℤ) : z.1 ≠ f i := fun eq => vertex ⟨(i,p.2),Prod.ext eq pY⟩
    have strict : z.1 ∈ Set.Ioo (f p.1) (f (p.1+1)) :=
      ⟨hp.1.1.lt_of_ne (loose _).symm,hp.1.2.lt_of_ne (loose _)⟩
    exact ⟨Prod.ext (cell_index hf strict hq.1) (hg.injective (pY.symm.trans qY)),rfl⟩
  · change z ∈ Set.uIcc (node f g p) (node f g (east p)) at hp
    change z ∈ Set.uIcc (node f g q) (node f g (north q)) at hq
    rw [horizontal_edge_eq hf] at hp
    rw [vertical_edge_eq hg] at hq
    exact (vertex ⟨(q.1,p.2),Prod.ext (Set.mem_singleton_iff.mp hq.1) (Set.mem_singleton_iff.mp hp.2)⟩).elim
  · change z ∈ Set.uIcc (node f g p) (node f g (north p)) at hp
    change z ∈ Set.uIcc (node f g q) (node f g (east q)) at hq
    rw [vertical_edge_eq hg] at hp
    rw [horizontal_edge_eq hf] at hq
    exact (vertex ⟨(p.1,q.2),Prod.ext (Set.mem_singleton_iff.mp hp.1) (Set.mem_singleton_iff.mp hq.2)⟩).elim
  · change z ∈ Set.uIcc (node f g p) (node f g (north p)) at hp
    change z ∈ Set.uIcc (node f g q) (node f g (north q)) at hq
    rw [vertical_edge_eq hg] at hp hq
    have pX := Set.mem_singleton_iff.mp hp.1
    have qX := Set.mem_singleton_iff.mp hq.1
    have loose (i : ℤ) : z.2 ≠ g i := fun eq => vertex ⟨(p.1,i),Prod.ext pX eq⟩
    have strict : z.2 ∈ Set.Ioo (g p.2) (g (p.2+1)) :=
      ⟨hp.2.1.lt_of_ne (loose _).symm,hp.2.2.lt_of_ne (loose _)⟩
    exact ⟨Prod.ext (hf.injective (pX.symm.trans qX)) (cell_index hg strict hq.2),rfl⟩

private theorem planar_line_coords (p q : Point) (t : ℝ) :
    AffineMap.lineMap p q t = (AffineMap.lineMap p.1 q.1 t,AffineMap.lineMap p.2 q.2 t) := by
  ext <;> simp [AffineMap.lineMap_apply_module']

private theorem scalar_line_image (a b : ℝ) :
    AffineMap.lineMap a b '' Set.Icc (0 : ℝ) 1 = Set.uIcc a b :=
  (segment_eq_image_lineMap ℝ a b).symm.trans (segment_eq_uIcc a b)

private theorem aligned_line_image {p q : Point} (axis : p.1 = q.1 ∨ p.2 = q.2) :
    AffineMap.lineMap p q '' Set.Icc (0 : ℝ) 1 = Set.uIcc p q := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    rw [planar_line_coords, Set.uIcc_prod_eq]
    exact ⟨scalar_line_image p.1 q.1 ▸ Set.mem_image_of_mem _ ht,
      scalar_line_image p.2 q.2 ▸ Set.mem_image_of_mem _ ht⟩
  · intro z hz
    rw [Set.uIcc_prod_eq] at hz
    rcases axis with vertical | horizontal
    · have fixed : z.1 = p.1 := by simpa [← vertical] using hz.1
      obtain ⟨t,ht,eq⟩ := (Set.mem_image _ _ _).mp ((scalar_line_image p.2 q.2).symm ▸ hz.2)
      exact ⟨t,ht,(planar_line_coords _ _ _).trans (Prod.ext (by simp [← vertical,fixed]) eq)⟩
    · have fixed : z.2 = p.2 := by simpa [← horizontal] using hz.2
      obtain ⟨t,ht,eq⟩ := (Set.mem_image _ _ _).mp ((scalar_line_image p.1 q.1).symm ▸ hz.1)
      exact ⟨t,ht,(planar_line_coords _ _ _).trans (Prod.ext eq (by simp [← horizontal,fixed]))⟩

private theorem unit_line_image {f g : ℤ → ℝ} {p q : Site} (h : neighbor p q) :
    AffineMap.lineMap (node f g p) (node f g q) '' Set.Icc (0 : ℝ) 1 =
      Set.uIcc (node f g p) (node f g q) := by
  apply aligned_line_image
  rcases h with h | h | h | h
  · subst q
    exact Or.inr rfl
  · subst q
    exact Or.inl rfl
  · subst p
    exact Or.inr rfl
  · subst p
    exact Or.inl rfl

private theorem unit_half_open_left {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p q : Site} (adj : neighbor p q) {t : ℝ} (ht : t < 1) {a : Site}
    (nodeEq : AffineMap.lineMap (node f g p) (node f g q) t = node f g a)
    (hit : node f g a ∈ Set.uIcc (node f g p) (node f g q)) : a = p := by
  obtain ⟨b,d,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ := unit_normal adj
  · rcases unit_edge_nodes hf hg d hit with eq | eq
    · exact eq
    · exfalso
      rw [eq] at nodeEq
      have ne := (node_injective hf hg).ne (step_ne d p)
      exact ht.ne (AffineMap.lineMap_eq_right_iff.mp nodeEq |>.resolve_left ne)
  · rw [Set.uIcc_comm] at hit
    rcases unit_edge_nodes hf hg d hit with eq | eq
    · exfalso
      rw [eq] at nodeEq
      have ne := (node_injective hf hg).ne (step_ne d q).symm
      exact ht.ne (AffineMap.lineMap_eq_right_iff.mp nodeEq |>.resolve_left ne)
    · exact eq

private theorem unit_half_open_intersection {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p q r s : Site} (pq : neighbor p q) (rs : neighbor r s) {t u : ℝ}
    (ht : t ∈ Set.Ico 0 1) (hu : u ∈ Set.Ico 0 1)
    (same : AffineMap.lineMap (node f g p) (node f g q) t =
      AffineMap.lineMap (node f g r) (node f g s) u) :
    p = r ∨ p = s ∧ q = r := by
  let z := AffineMap.lineMap (node f g p) (node f g q) t
  have left : z ∈ Set.uIcc (node f g p) (node f g q) :=
    unit_line_image pq ▸ Set.mem_image_of_mem _ (show t ∈ Set.Icc 0 1 from ⟨ht.1,ht.2.le⟩)
  have right : z ∈ Set.uIcc (node f g r) (node f g s) := by
    change AffineMap.lineMap (node f g p) (node f g q) t ∈ _
    rw [same, ← unit_line_image rs]
    exact Set.mem_image_of_mem _ ⟨hu.1,hu.2.le⟩
  have overlap : (∃ a, z = node f g a) ∨ p = r ∨ p = s ∧ q = r := by
    obtain ⟨a,d,hA⟩ := unit_normal pq
    obtain ⟨b,e,hB⟩ := unit_normal rs
    have atA : z ∈ Set.uIcc (node f g a) (node f g (step d a)) := by
      rcases hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact left
      · rwa [Set.uIcc_comm] at left
    have atB : z ∈ Set.uIcc (node f g b) (node f g (step e b)) := by
      rcases hB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact right
      · rwa [Set.uIcc_comm] at right
    rcases unit_intersection hf hg d e atA atB with hit | ⟨rfl,rfl⟩
    · exact Or.inl hit
    · rcases hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
      · exact Or.inr (Or.inl rfl)
  rcases overlap with ⟨a,atA⟩ | done
  · have lp := unit_half_open_left hf hg pq ht.2 atA (atA ▸ left)
    have rp := unit_half_open_left hf hg rs hu.2 (same.symm.trans atA) (atA ▸ right)
    exact Or.inl (lp.symm.trans rp)
  · exact done

private noncomputable def ramp (t : ℝ) : ℝ := min (max t 0) 1

private theorem ramp_zero {t : ℝ} (h : t ≤ 0) : ramp t = 0 := by
  rw [ramp,max_eq_right h,min_eq_left zero_le_one]

private theorem ramp_one {t : ℝ} (h : 1 ≤ t) : ramp t = 1 := by
  rw [ramp,min_eq_right (h.trans (le_max_left _ _))]

private theorem ramp_middle {t : ℝ} (h : t ∈ Set.Icc 0 1) : ramp t = t := by
  rw [ramp,max_eq_left h.1,min_eq_left h.2]

private theorem continuous_ramp : Continuous ramp :=
  (continuous_id.max continuous_const).min continuous_const

private noncomputable def interp (n : ℕ) (v : ℕ → Point) (t : ℝ) : Point :=
  v 0 + ∑ j ∈ Finset.range n, ramp (t-(j : ℝ)) • (v (j+1)-v j)

private theorem continuous_interp (n : ℕ) (v : ℕ → Point) : Continuous (interp n v) :=
  continuous_const.add (continuous_finsetSum _ fun _j _ =>
    (continuous_ramp.comp (continuous_id.sub continuous_const)).smul continuous_const)

private theorem interp_on {n : ℕ} (v : ℕ → Point) {i : ℕ} (hi : i < n) {t : ℝ}
    (atI : t ∈ Set.Icc (i : ℝ) ((i : ℝ)+1)) :
    interp n v t = AffineMap.lineMap (v i) (v (i+1)) (t-(i : ℝ)) := by
  let term (j : ℕ) := ramp (t-(j : ℝ)) • (v (j+1)-v j)
  have prior : (∑ j ∈ Finset.range i, term j) = v i - v 0 := by
    calc
      _ = ∑ j ∈ Finset.range i, (v (j+1)-v j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have le : (j : ℝ)+1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        have full := ramp_one (show 1 ≤ t-(j : ℝ) by linarith [atI.1])
        simp only [term,full,one_smul]
      _ = _ := Finset.sum_range_sub v i
  have after : (∑ j ∈ Finset.range (n-(i+1)), term (i+1+j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have le : (i : ℝ)+1 ≤ ((i+1+j : ℕ) : ℝ) := by
      exact_mod_cast (show i+1 ≤ i+1+j by omega)
    have empty := ramp_zero (show t-((i+1+j : ℕ) : ℝ) ≤ 0 by linarith [atI.2])
    simp only [term,empty,zero_smul]
  have middle : t-(i : ℝ) ∈ Set.Icc 0 1 := ⟨by linarith [atI.1],by linarith [atI.2]⟩
  have split : i+1+(n-(i+1)) = n := Nat.add_sub_of_le (Nat.succ_le_of_lt hi)
  change v 0 + (∑ j ∈ Finset.range n, term j) = _
  calc
    _ = v 0 + ((∑ j ∈ Finset.range (i+1), term j) +
        ∑ j ∈ Finset.range (n-(i+1)), term (i+1+j)) := by
      rw [← Finset.sum_range_add,split]
    _ = _ := by
      rw [after,add_zero,Finset.sum_range_succ,prior]
      change v 0 + (v i - v 0 + ramp (t-(i : ℝ)) • (v (i+1)-v i)) = _
      rw [ramp_middle middle,AffineMap.lineMap_apply_module']
      abel

private theorem time_slot {n : ℕ} {t : ℝ} (h : t ∈ Set.Ico 0 (n : ℝ)) :
    ∃ i < n, t ∈ Set.Ico (i : ℝ) ((i : ℝ)+1) := by
  let A := (Finset.range n).filter fun i : ℕ => (i : ℝ) ≤ t
  have npos : 0 < n := by exact_mod_cast h.1.trans_lt h.2
  have A0 : 0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr npos,by simpa using h.1⟩
  let i := A.max' ⟨0,A0⟩
  obtain ⟨bound,lower⟩ := Finset.mem_filter.mp (A.max'_mem ⟨0,A0⟩)
  have hi := Finset.mem_range.mp bound
  refine ⟨i,hi,lower,?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with short | last
  · by_contra! late
    have cast : ((i+1 : ℕ) : ℝ) ≤ t := by simpa using late
    have next : i+1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr short,cast⟩
    have impossible : i+1 ≤ i := A.le_max' _ next
    omega
  · have eq : (i : ℝ)+1 = (n : ℝ) := by exact_mod_cast last
    rw [eq]
    exact h.2

private theorem time_slot_closed {n : ℕ} (pos : 0 < n) {t : ℝ} (h : t ∈ Set.Icc 0 (n : ℝ)) :
    ∃ i < n, t ∈ Set.Icc (i : ℝ) ((i : ℝ)+1) := by
  rcases h.2.lt_or_eq with below | equal
  · obtain ⟨i,hi,held⟩ := time_slot ⟨h.1,below⟩
    exact ⟨i,hi,held.1,held.2.le⟩
  · have last : n-1 < n := by omega
    have top : ((n-1 : ℕ) : ℝ)+1 = (n : ℝ) := by exact_mod_cast (show n-1+1=n by omega)
    exact ⟨n-1,last,by rw [equal]; exact_mod_cast (Nat.sub_le n 1), by rw [equal,top]⟩

private theorem no_cycle_reverse {n : ℕ} (size : 3 ≤ n) {x : ℕ → Site}
    (ends : x n = x 0) (inj : Set.InjOn x (Set.Iio n))
    {i j : ℕ} (hi : i < n) (hj : j < n) (one : x i = x (j+1)) (two : x (i+1) = x j) : False := by
  have forward {a b : ℕ} (ha : a < n) (hb : b < n) (le : a ≤ b)
      (h₁ : x a = x (b+1)) (h₂ : x (a+1) = x b) : False := by
    have n0 : (0 : ℕ) ∈ Set.Iio n := by change 0 < n; omega
    by_cases last : a+1=n
    · have base : x b = x 0 := h₂.symm.trans (last.symm ▸ ends)
      have atZero := inj hb n0 base
      omega
    · have succ : a+1 ∈ Set.Iio n := by change a+1 < n; omega
      have bEq := inj succ hb h₂
      by_cases final : b+1=n
      · have base : x a = x 0 := h₁.trans (final.symm ▸ ends)
        have atZero := inj ha n0 base
        omega
      · have next : b+1 ∈ Set.Iio n := by change b+1 < n; omega
        have impossible := inj ha next h₁
        omega
  rcases le_total i j with le | le
  · exact forward hi hj le one two
  · exact forward hj hi le two.symm one.symm

/-- The ordered unit edges of a grid cycle give a simple continuous
traversal whose image is exactly the drawing. -/
theorem cycle_curve {H : Net} {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (cy : cycle H) :
    ∃ γ : ℝ → Point, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧
      Set.InjOn γ (Set.Ico 0 1) ∧ γ '' Set.Icc 0 1 = lines f g H := by
  obtain ⟨n,size,x,ends,inj,ordered⟩ := order_cycle cy
  have npos : 0 < n := by omega
  have nposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast npos
  have edgeAt (i : ℕ) (hi : i < n) : H (x i) (x (i+1)) :=
    (ordered _ _).mpr ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩
  have unit (i : ℕ) (hi : i < n) : neighbor (x i) (x (i+1)) := cy.1.unit (edgeAt i hi)
  let v (i : ℕ) := node f g (x i)
  let γ (t : ℝ) := interp n v ((n : ℝ)*t)
  refine ⟨γ,((continuous_interp n v).comp (continuous_const.mul continuous_id)).continuousOn,?_,?_,?_⟩
  · have start : interp n v 0 = v 0 := by
      rw [interp_on v npos (show (0 : ℝ) ∈ Set.Icc ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1) from ⟨by simp,by simp⟩)]
      simp
    have last : n-1+1=n := by omega
    have endTime : (n : ℝ) = ((n-1 : ℕ) : ℝ)+1 := by exact_mod_cast last.symm
    have finish : interp n v n = v n := by
      rw [interp_on v (show n-1<n by omega)
        (show (n : ℝ) ∈ Set.Icc ((n-1 : ℕ) : ℝ) (((n-1 : ℕ) : ℝ)+1) from
          ⟨by exact_mod_cast Nat.sub_le n 1,endTime.le⟩)]
      rw [show (n : ℝ)-((n-1 : ℕ) : ℝ) = 1 by linarith, AffineMap.lineMap_apply_one,last]
    change interp n v ((n : ℝ)*0) = interp n v ((n : ℝ)*1)
    rw [mul_zero,mul_one,start,finish]
    exact congrArg (node f g) ends.symm
  · intro a ha b hb same
    have atA : (n : ℝ)*a ∈ Set.Ico 0 (n : ℝ) :=
      ⟨mul_nonneg nposR.le ha.1, by simpa using mul_lt_mul_of_pos_left ha.2 nposR⟩
    have atB : (n : ℝ)*b ∈ Set.Ico 0 (n : ℝ) :=
      ⟨mul_nonneg nposR.le hb.1, by simpa using mul_lt_mul_of_pos_left hb.2 nposR⟩
    obtain ⟨i,hi,ai⟩ := time_slot atA
    obtain ⟨j,hj,bj⟩ := time_slot atB
    change interp n v ((n : ℝ)*a) = interp n v ((n : ℝ)*b) at same
    rw [interp_on v hi ⟨ai.1,ai.2.le⟩,interp_on v hj ⟨bj.1,bj.2.le⟩] at same
    have iTime : (n : ℝ)*a-(i : ℝ) ∈ Set.Ico 0 1 := ⟨by linarith [ai.1],by linarith [ai.2]⟩
    have jTime : (n : ℝ)*b-(j : ℝ) ∈ Set.Ico 0 1 := ⟨by linarith [bj.1],by linarith [bj.2]⟩
    rcases unit_half_open_intersection hf hg (unit i hi) (unit j hj) iTime jTime same with equal | ⟨rev₁,rev₂⟩
    · have eqI := inj hi hj equal
      subst j
      have distinct : v i ≠ v (i+1) := by
        obtain ⟨p,d,(⟨atI,atNext⟩ | ⟨atNext,atI⟩)⟩ := unit_normal (unit i hi)
        · exact (node_injective hf hg).ne (by rw [atI,atNext]; exact step_ne d p)
        · exact (node_injective hf hg).ne (by rw [atI,atNext]; exact (step_ne d p).symm)
      have eqT := AffineMap.lineMap_injective ℝ distinct same
      apply mul_left_cancel₀ nposR.ne'
      linarith
    · exact (no_cycle_reverse size ends inj hi hj rev₁ rev₂).elim
  · apply Set.Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      have atT : (n : ℝ)*t ∈ Set.Icc 0 (n : ℝ) :=
        ⟨mul_nonneg nposR.le ht.1, by simpa using mul_le_mul_of_nonneg_left ht.2 nposR.le⟩
      obtain ⟨i,hi,whereT⟩ := time_slot_closed npos atT
      refine ⟨x i,x (i+1),edgeAt i hi,?_⟩
      change interp n v ((n : ℝ)*t) ∈ _
      rw [interp_on v hi whereT,← unit_line_image (unit i hi)]
      exact Set.mem_image_of_mem _ ⟨by linarith [whereT.1],by linarith [whereT.2]⟩
    · rintro z ⟨p,q,pq,loc⟩
      obtain ⟨i,hi,orientation⟩ := (ordered p q).mp pq
      have on : z ∈ Set.uIcc (node f g (x i)) (node f g (x (i+1))) := by
        rcases orientation with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact loc
        · rwa [Set.uIcc_comm] at loc
      rw [← unit_line_image (unit i hi)] at on
      obtain ⟨u,hu,eq⟩ := on
      have aLe : (i : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hi)
      have atN : (n : ℝ)*(((i : ℝ)+u)/(n : ℝ)) = (i : ℝ)+u := by
        rw [mul_comm,div_mul_cancel₀ _ nposR.ne']
      refine ⟨((i : ℝ)+u)/(n : ℝ),
        ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hu.1) nposR.le,
          (div_le_one nposR).mpr (by linarith [hu.2])⟩,?_⟩
      change interp n v ((n : ℝ)*(((i : ℝ)+u)/(n : ℝ))) = z
      rw [atN,interp_on v hi (show (i : ℝ)+u ∈ Set.Icc (i : ℝ) ((i : ℝ)+1) from
        ⟨by linarith [hu.1],by linarith [hu.2]⟩),add_sub_cancel_left]
      exact eq

end Lax610153Proofs
