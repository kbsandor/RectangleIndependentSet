import Lax610153.LinkChains
import Lax610153Proofs.AxisLinks

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.LinkChains

private def sublinks (m : ℕ) (y : ℕ → Point) (n : ℕ) (x : ℕ → Point) :=
  ∀ j < m, ∃ i < n, Set.uIcc (y j) (y (j+1)) ⊆ Set.uIcc (x i) (x (i+1))

private theorem sublinks_trans {m n k : ℕ} {y x z : ℕ → Point}
    (hy : sublinks m y n x) (hx : sublinks n x k z) : sublinks m y k z := by
  intro j hj
  obtain ⟨i, hi, sub⟩ := hy j hj
  obtain ⟨l, hl, cover⟩ := hx i hi
  exact ⟨l, hl, sub.trans cover⟩

private theorem sublinks_chain {P : Region} {m n : ℕ} {y x : ℕ → Point}
    (path : axisChain P n x) (sub : sublinks m y n x) : axisChain P m y := by
  intro j hj
  obtain ⟨i, hi, link⟩ := sub j hj
  exact ⟨(axis_interval (path i hi).1 (link Set.left_mem_uIcc) (link Set.right_mem_uIcc)).1,
    link.trans (path i hi).2⟩

private theorem same_ray {a b c p : ℝ}
    (ab : p ∈ Set.uIcc a b) (bc : p ∈ Set.uIcc b c) (ne : p ≠ b) :
    c ∈ Set.uIcc a b ∨ a ∈ Set.uIcc b c := by
  rcases Set.mem_uIcc.mp ab with ⟨ap,pb⟩ | ⟨bp,pa⟩ <;>
    rcases Set.mem_uIcc.mp bc with ⟨b'p,pc⟩ | ⟨cp,pb'⟩
  · exact (ne (le_antisymm pb b'p)).elim
  · rcases le_total a c with ac | ca
    · exact Or.inl (Set.mem_uIcc_of_le ac (cp.trans pb))
    · exact Or.inr (Set.mem_uIcc_of_ge ca (ap.trans pb'))
  · rcases le_total a c with ac | ca
    · exact Or.inr (Set.mem_uIcc_of_le (bp.trans pa) ac)
    · exact Or.inl (Set.mem_uIcc_of_ge (b'p.trans pc) ca)
  · exact (ne (le_antisymm pb' bp)).elim

private theorem adjacent_shortcut {a b c p : Point} (ab : aligned a b) (bc : aligned b c)
    (hp : p ∈ Set.uIcc a b) (hq : p ∈ Set.uIcc b c) (ne : p ≠ b) :
    Set.uIcc a c ⊆ Set.uIcc a b ∨ Set.uIcc a c ⊆ Set.uIcc b c := by
  rw [Set.uIcc_prod_eq] at hp hq
  rcases ab with ab | ab <;> rcases bc with bc | bc
  · have x : p.1 = b.1 := by simpa [ab] using hp.1
    have dy : p.2 ≠ b.2 := fun eq => ne (Prod.ext x eq)
    rcases same_ray hp.2 hq.2 dy with inner | inner
    · exact Or.inl (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_prod_eq]; exact ⟨by simp [ab,bc],inner⟩))
    · exact Or.inr (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_prod_eq]; exact ⟨by simp [ab,bc],inner⟩) Set.right_mem_uIcc)
  · have x : p.1 = b.1 := by simpa [ab] using hp.1
    have y : p.2 = b.2 := by simpa [bc] using hq.2
    exact (ne (Prod.ext x y)).elim
  · have x : p.1 = b.1 := by simpa [bc] using hq.1
    have y : p.2 = b.2 := by simpa [ab] using hp.2
    exact (ne (Prod.ext x y)).elim
  · have y : p.2 = b.2 := by simpa [ab] using hp.2
    have dx : p.1 ≠ b.1 := fun eq => ne (Prod.ext eq y)
    rcases same_ray hp.1 hq.1 dx with inner | inner
    · exact Or.inl (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_prod_eq]; exact ⟨inner,by simp [ab,bc]⟩))
    · exact Or.inr (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_prod_eq]; exact ⟨inner,by simp [ab,bc]⟩) Set.right_mem_uIcc)

private theorem cut_between {m i k : ℕ} {y : ℕ → Point}
    (separated : i+1 < k) (endIn : k ≤ m)
    (direct : ∃ r < m, Set.uIcc (y i) (y k) ⊆ Set.uIcc (y r) (y (r+1))) :
    ∃ m' < m, ∃ z, z 0 = y 0 ∧ z m' = y m ∧ sublinks m' z m y := by
  let skip := k - (i+1)
  let m' := m - skip
  let z (r : ℕ) := if r ≤ i then y r else y (r+skip)
  have sync : i+1+skip = k := by dsimp [skip]; omega
  have back : m'+skip = m := by dsimp [m']; omega
  have room : i+1 ≤ m' := by dsimp [m']; omega
  have smaller : m' < m := by dsimp [m']; omega
  refine ⟨m', smaller, z, by simp [z], ?_, ?_⟩
  · simp only [z, if_neg (by omega : ¬ m' ≤ i), back]
  · intro r hr
    rcases lt_trichotomy r i with earlier | equal | later
    · refine ⟨r,hr.trans smaller,?_⟩
      simp only [z, if_pos earlier.le, if_pos (by omega : r+1 ≤ i)]
      exact Set.Subset.rfl
    · subst r
      simpa only [z, if_pos (le_rfl : i ≤ i), if_neg (by omega : ¬ i+1 ≤ i), sync] using direct
    · refine ⟨r+skip, by omega, ?_⟩
      simp only [z, if_neg (not_le.mpr later), if_neg (by omega : ¬ r+1 ≤ i),
        show r+1+skip = r+skip+1 by omega]
      exact Set.Subset.rfl

private theorem cut_at_crossing {m i j : ℕ} {y : ℕ → Point} {p : Point}
    (gap : i+1 < j) (endIn : j < m)
    (crossI : p ∈ Set.uIcc (y i) (y (i+1))) (crossJ : p ∈ Set.uIcc (y j) (y (j+1))) :
    ∃ m' < m, ∃ z, z 0 = y 0 ∧ z m' = y m ∧ sublinks m' z m y := by
  let skip := j - (i+1)
  let m' := m - skip
  let z (r : ℕ) := if r ≤ i then y r else if r = i+1 then p else y (r+skip)
  have sync : i+2+skip = j+1 := by dsimp [skip]; omega
  have back : m'+skip = m := by dsimp [m']; omega
  have room : i+2 ≤ m' := by dsimp [m']; omega
  have smaller : m' < m := by dsimp [m']; omega
  refine ⟨m', smaller, z, by simp [z], ?_, ?_⟩
  · simp only [z, if_neg (by omega : ¬ m' ≤ i), if_neg (by omega : m' ≠ i+1), back]
  · intro r hr
    rcases lt_trichotomy r i with earlier | equal | later
    · refine ⟨r, hr.trans smaller, ?_⟩
      simp only [z, if_pos earlier.le, if_pos (by omega : r+1 ≤ i)]
      exact Set.Subset.rfl
    · subst r
      refine ⟨i, by omega, ?_⟩
      simp only [z, if_pos (le_rfl : i ≤ i), if_neg (by omega : ¬ i+1 ≤ i)]
      exact Set.uIcc_subset_uIcc_left crossI
    · by_cases next : r = i+1
      · subst r
        refine ⟨j,endIn,?_⟩
        have index : i+1+1+skip = j+1 := by omega
        simp only [z, if_neg (by omega : ¬ i+1 ≤ i),
          if_neg (by omega : ¬ i+1+1 ≤ i), if_neg (by omega : i+1+1 ≠ i+1), index]
        exact Set.uIcc_subset_uIcc_right crossJ
      · refine ⟨r+skip, by omega, ?_⟩
        simp only [z, if_neg (not_le.mpr later), if_neg next, if_neg (by omega : ¬ r+1 ≤ i),
          if_neg (by omega : r+1 ≠ i+1), show r+1+skip = r+skip+1 by omega]
        exact Set.Subset.rfl

private theorem delete_flat_link {m i : ℕ} {y : ℕ → Point} (hi : i < m)
    (flat : y i = y (i+1)) :
    ∃ m' < m, ∃ z, z 0 = y 0 ∧ z m' = y m ∧ sublinks m' z m y := by
  by_cases last : i+1 = m
  · refine ⟨i, hi, y, rfl, flat.trans (congrArg y last), ?_⟩
    exact fun j hj => ⟨j,hj.trans hi,Set.Subset.rfl⟩
  · refine cut_between (i := i) (k := i+2) (by omega) (by omega) ?_
    exact ⟨i+1, by omega, by rw [flat]⟩

/-- Remove loops while preserving the endpoints and keeping each resulting
link within a single link of the source walk. -/
theorem erase_loops {P : Region} {n : ℕ} {x : ℕ → Point} (path : axisChain P n x) :
    ∃ m ≤ n, ∃ y, axisChain P m y ∧ simpleChain m y ∧ y 0 = x 0 ∧ y m = x n ∧
      ∀ j < m, ∃ i < n, Set.uIcc (y j) (y (j+1)) ⊆ Set.uIcc (x i) (x (i+1)) := by
  classical
  let viable (m : ℕ) := ∃ y, y 0 = x 0 ∧ y m = x n ∧ sublinks m y n x
  have inhabited : ∃ m, viable m := ⟨n,x,rfl,rfl,fun i hi => ⟨i,hi,Set.Subset.rfl⟩⟩
  let m := Nat.find inhabited
  obtain ⟨y, start, finish, sub⟩ := Nat.find_spec inhabited
  have minimal (l : ℕ) (small : l < m) : ¬ viable l :=
    fun existsY => small.not_ge (Nat.find_min' inhabited existsY)
  have noShortcut : ¬ ∃ m' < m, ∃ z, z 0 = y 0 ∧ z m' = y m ∧ sublinks m' z m y := by
    rintro ⟨m', smaller, z, first, last, contained⟩
    exact minimal m' smaller ⟨z, first.trans start, last.trans finish, sublinks_trans contained sub⟩
  have chain : axisChain P m y := sublinks_chain path sub
  refine ⟨m, Nat.find_min' inhabited ⟨x,rfl,rfl,fun i hi => ⟨i,hi,Set.Subset.rfl⟩⟩,
    y,chain, ⟨?_,?_⟩, start,finish,sub⟩
  · exact fun i hi eq => noShortcut (delete_flat_link hi eq)
  · intro i j ij hj p hp hq
    by_cases neighboring : j = i+1
    · subst j
      refine ⟨rfl, ?_⟩
      by_contra different
      rcases adjacent_shortcut (chain i (by omega)).1 (chain (i+1) hj).1 hp hq different with keep | keep
      · exact noShortcut (cut_between (i := i) (k := i+2) (by omega) (by omega)
          ⟨i,by omega,keep⟩)
      · exact noShortcut (cut_between (i := i) (k := i+2) (by omega) (by omega)
          ⟨i+1,hj,keep⟩)
    · exact (noShortcut (cut_at_crossing (by omega) hj hp hq)).elim

end Lax610153Proofs
