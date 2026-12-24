import Lax610153.Corridors
import Lax610153Proofs.FlatRoof

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Shells Lax610153.Corridors
open scoped Classical

/-- Place a corridor around the rectangle of a highest selected shell.
Its neck starts above the other shells and runs to the parent frontier. -/
theorem place_corridor
    {n : ℕ} {R : Fin n → Box ℕ} {V X : Family n} {F P : Region} {Q : Fin n → Box ℝ}
    (rect : ∀ i, proper (R i)) (h : ShellFamily R V F Q) (reg : IsRegion P)
    (sub : X ⊆ V) (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P) (ne : X.Nonempty) :
    ∃ i ∈ X, ∃ e : Corridor, room e ⊆ P ∧ roof e ⊆ frontier P ∧
      closed (R i) ⊆ interior (room e) ∧
      ∀ j ∈ X, j ≠ i → Disjoint (room e) (boxSet (Q j)) := by
  let top (i : Fin n) := (Q i).y.hi
  obtain ⟨i,hi,highest⟩ := Finset.exists_max_image X top ne
  have lowerTop (j : Fin n) (hj : j ∈ X) (diff : j ≠ i) : top j < top i := by
    refine lt_of_le_of_ne (highest j hj) ?_
    intro same
    have inJ : top j ∈ coordinates (Q j).y := by simp [top,coordinates]
    have inI : top i ∈ coordinates (Q i).y := by simp [top,coordinates]
    exact Set.disjoint_left.mp (h.y (sub hj) (sub hi) diff) inJ (same.symm ▸ inI)
  let xl : ℝ := (R i).x.lo
  let xr : ℝ := (R i).x.hi
  let yl : ℝ := (R i).y.lo
  let yr : ℝ := (R i).y.hi
  have xlr : xl ≤ xr := Nat.cast_le.mpr (rect i).1.le
  have ylr : yl ≤ yr := Nat.cast_le.mpr (rect i).2.le
  have bottom := h.encloses i (show (xl,yl) ∈ closed (R i) from ⟨⟨le_rfl,xlr⟩,le_rfl,ylr⟩)
  have upper := h.encloses i (show (xr,yr) ∈ closed (R i) from ⟨⟨xlr,le_rfl⟩,ylr,le_rfl⟩)
  rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc] at bottom upper
  obtain ⟨a,xa,ax⟩ := exists_between bottom.1.1
  obtain ⟨d,xd,dx⟩ := exists_between upper.1.2
  obtain ⟨u,yu,uy⟩ := exists_between bottom.2.1
  let level (j : Fin n) := if j = i then yr else top j
  have levelLow (j : Fin n) (hj : j ∈ X) : level j < top i := by
    by_cases eq : j = i
    · simpa only [level,eq,if_true] using upper.2.2
    · simpa only [level,eq,if_false] using lowerTop j hj eq
  obtain ⟨k,hk,highLevel⟩ := Finset.exists_max_image X level ne
  obtain ⟨v,above,vtop⟩ := exists_between (levelLow k hk)
  have yv : yr < v := by
    have le := (highLevel i hi).trans_lt above
    simpa only [level,if_pos rfl] using le
  have others (j : Fin n) (hj : j ∈ X) (diff : j ≠ i) : top j < v := by
    have le := (highLevel j hj).trans_lt above
    simpa only [level,if_neg diff] using le
  have ad : a < d := ax.trans_le (xlr.trans xd.le)
  have uv : u < v := uy.trans_le (ylr.trans yv.le)
  have line : ∀ z ∈ Set.Ioo a d, (z,v) ∈ interior P := by
    intro z hz
    apply interior_mono (fit i hi)
    rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨⟨xa.trans hz.1,hz.2.trans dx⟩,yu.trans uv,vtop⟩
  obtain ⟨b,c,w,ab,bc,cd,vw,neckIn,roofFront⟩ := flat_roof reg ad line
  let e : Corridor := ⟨a,b,c,d,u,v,w,ab,bc,cd,uv,vw⟩
  have baseIn : base e ⊆ boxSet (Q i) := by
    intro z hz
    exact ⟨⟨xa.le.trans hz.1.1,hz.1.2.trans dx.le⟩,
      ⟨yu.le.trans hz.2.1,hz.2.2.trans vtop.le⟩⟩
  have strict : closed (R i) ⊆ interior (base e) := by
    unfold base
    rw [interior_prod_eq,interior_Icc,interior_Icc]
    intro z hz
    exact ⟨⟨ax.trans_le hz.1.1,hz.1.2.trans_lt xd⟩,uy.trans_le hz.2.1,hz.2.2.trans_lt yv⟩
  refine ⟨i,hi,e,Set.union_subset (baseIn.trans (fit i hi)) neckIn,roofFront,
    strict.trans (interior_mono Set.subset_union_left),?_⟩
  intro j hj diff
  apply Set.disjoint_left.mpr
  intro z hz inJ
  rcases hz with basePoint | neckPoint
  · exact Set.disjoint_left.mp (h.separate (sub hi) (sub hj) diff.symm) (baseIn basePoint) inJ
  · exact (others j hj diff).not_ge (neckPoint.2.1.trans inJ.2.2)

end Lax610153Proofs
