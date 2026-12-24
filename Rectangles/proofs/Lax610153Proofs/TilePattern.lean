import Lax610153.Patterns
import Lax610153Proofs.CornerSum
import Lax610153Proofs.MixedResults

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Patterns Lax610153.Groups

variable {B R : Cell} {M D : Set Rod} {L : Labels} {d e : Dir} {v : Bool} {u y : ℝ}

private def flipSign (d : Dir) (v : Bool) : Dir :=
  if v then (!d.1, d.2) else (d.1, !d.2)

private theorem flip_sign (d : Dir) (v : Bool) :
    sign (flipSign d v) v = !sign d v := by
  cases v <;> rfl

private theorem flip_other (d : Dir) (v : Bool) :
    sign (flipSign d v) (!v) = sign d (!v) := by
  cases v <;> rfl

private theorem flip_ne (d : Dir) (v : Bool) : sign (flipSign d v) v ≠ sign d v := by
  rw [flip_sign]
  cases sign d v <;> decide

private theorem opposite_ne (v : Bool) : v ≠ !v := by
  cases v <;> decide

private theorem sign_pair {d e : Dir} {v : Bool} (a : sign d v = sign e v)
    (b : sign d (!v) = sign e (!v)) : d = e := by
  cases v
  · exact Prod.ext b a
  · exact Prod.ext a b

private theorem side_name {d e : Dir} {v : Bool} (h : sign d v = sign e v) :
    nameAt L d v = nameAt L e v := by
  cases v <;> simp [sign, nameAt, horizontal, vertical] at h ⊢ <;> rw [h]

private theorem side_coord {d e : Dir} {v : Bool} (h : sign d v = sign e v) :
    coord (corner R d) v = coord (corner R e) v := by
  cases v <;> simp [sign, coord, corner] at h ⊢ <;> rw [h]

private theorem side_coord_ne {d e : Dir} {v : Bool} (r : proper R)
    (h : sign d v ≠ sign e v) : coord (corner R d) v ≠ coord (corner R e) v := by
  cases v
  · change d.2 ≠ e.2 at h
    change edge R.y d.2 ≠ edge R.y e.2
    cases hd : d.2 <;> cases he : e.2 <;> simp_all [edge, r.2.ne, r.2.ne']
  · change d.1 ≠ e.1 at h
    change edge R.x d.1 ≠ edge R.x e.1
    cases hd : d.1 <;> cases he : e.1 <;> simp_all [edge, r.1.ne, r.1.ne']

private theorem same_spine_side {d e : Dir} {v : Bool} (h : sign d v = sign e v) :
    onSpine M R L d v ↔ onSpine M R L e v := by
  unfold onSpine
  rw [side_name h, side_coord h]

private theorem pure_names {d : Dir} (hd : ¬ MixedAt L d) (v : Bool) :
    nameAt L d v = nameAt L d (!v) := by
  have eq : horizontal L d = vertical L d := not_ne_iff.mp hd
  cases v <;> simp [nameAt, eq]

private theorem pair_names (d : Dir) (v : Bool) :
    pairAt L d = {nameAt L d v, nameAt L d (!v)} := by
  ext a
  cases v <;> simp [pairAt, nameAt, or_comm]

private theorem same_axis (m : SpinesOf D M) {a : Option ℕ} {w : Bool} {z : ℝ}
    (h : spineAt M a v y) (k : spineAt M a w z) : v = w ∧ y = z := by
  obtain ⟨i, hi, il, iv, iy⟩ := h
  obtain ⟨j, hj, jl, jv, jy⟩ := k
  have eq : i = j := m.labels hi hj (Option.some.inj (il.trans jl.symm))
  subst j
  exact ⟨iv.symm.trans jv, iy.symm.trans jy⟩

private theorem away_from_mixed {f : Dir} (two : mixed L = 2) (hd : MixedAt L d)
    (he : MixedAt L e) (ne : d ≠ e) (hfd : f ≠ d) (hfe : f ≠ e) :
    ¬ MixedAt L f := by
  obtain ⟨a, b, _, classify, _⟩ := two_changes two
  intro hf
  have hd' := (classify d).mp hd
  have he' := (classify e).mp he
  have hf' := (classify f).mp hf
  grind

private theorem name_supported {f : Dir} (two : mixed L = 2) (hd : MixedAt L d)
    (v : Bool) : nameAt L f v ∈ pairAt L d := by
  obtain ⟨a, _, _, classify, support⟩ := two_changes two
  have ha := (classify a).mpr (Or.inl rfl)
  rw [show pairAt L d = pairAt L a from mixed_pair two hd ha]
  cases v
  · exact (support f).1
  · exact (support f).2

private theorem pure_sides {f : Dir} (g : LocalRule M R L) (hf : ¬ MixedAt L f)
    (v : Bool) : onSpine M R L f v ∨ onSpine M R L f (!v) := by
  cases v
  · exact (g f).1 hf
  · exact ((g f).1 hf).symm

/-- Opposite two mixed corners on one side, the two pure corners share a spine side. -/
theorem same_side_axis (m : SpinesOf D M) (r : proper R) (g : LocalRule M R L)
    (two : mixed L = 2) (hd : MixedAt L d) (he : MixedAt L e) (ne : d ≠ e)
    (eq : sign d v = sign e v) :
    axisOf M (pairAt L d) v
      (coord (corner R (if v then (!d.1,d.2) else (d.1,!d.2))) v) := by
  let f := flipSign d v
  let k := flipSign e v
  change axisOf M (pairAt L d) v (coord (corner R f) v)
  have fk : sign f v = sign k v := by
    simpa only [f, k, flip_sign] using congrArg Bool.not eq
  have hd' : sign f v ≠ sign d v := flip_ne d v
  have he' : sign k v ≠ sign e v := flip_ne e v
  have fp : ¬ MixedAt L f := away_from_mixed two hd he ne
    (fun h => hd' (congrArg (fun a => sign a v) h))
    (fun h => hd' ((congrArg (fun a => sign a v) h).trans eq.symm))
  have kp : ¬ MixedAt L k := away_from_mixed two hd he ne
    (fun h => he' ((congrArg (fun a => sign a v) h).trans eq))
    (fun h => he' (congrArg (fun a => sign a v) h))
  have found : onSpine M R L f v := by
    rcases pure_sides g fp v with h | h
    · exact h
    rcases pure_sides g kp v with j | j
    · exact (same_spine_side fk).mpr j
    have lab : nameAt L f (!v) = nameAt L k (!v) :=
      (pure_names fp v).symm.trans ((side_name fk).trans (pure_names kp v))
    have non : sign f (!v) ≠ sign k (!v) := by
      simpa only [f, k, flip_other] using fun heq => ne (sign_pair eq heq)
    change spineAt M (nameAt L k (!v)) (!v) (coord (corner R k) (!v)) at j
    rw [← lab] at j
    exact (side_coord_ne r non (same_axis m h j).2).elim
  exact ⟨nameAt L f v, name_supported two hd v, found⟩

private theorem eq_from_ne {a b c : Bool} (h : a ≠ c) (k : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- With perpendicular spines, a mixed corner cannot be opposite the other mixed corner. -/
theorem no_diagonal (m : SpinesOf D M) (g : LocalRule M R L) (two : mixed L = 2)
    (hd : MixedAt L d) (he : MixedAt L e) (out : spineAt M (nameAt L d v) (!v) u)
    (other : axisOf M (pairAt L d) v y) :
    sign d v = sign e v ∨ sign d (!v) = sign e (!v) := by
  by_contra h
  push Not at h
  obtain ⟨hv, hw⟩ := h
  have ne : d ≠ e := fun eq => hv (congrArg (fun a => sign a v) eq)
  let f := flipSign d v
  let k := flipSign d (!v)
  have fh : sign f (!v) = sign d (!v) := flip_other d v
  have kh : sign k v = sign d v := by simpa [k] using flip_other d (!v)
  have fne : sign f v ≠ sign d v := flip_ne d v
  have kne : sign k (!v) ≠ sign d (!v) := flip_ne d (!v)
  have fe : sign f v = sign e v := eq_from_ne fne hv.symm
  have ke : sign k (!v) = sign e (!v) := eq_from_ne kne hw.symm
  have fp : ¬ MixedAt L f := away_from_mixed two hd he ne
    (fun eq => fne (congrArg (fun a => sign a v) eq))
    (fun eq => hw (fh.symm.trans (congrArg (fun a => sign a (!v)) eq)))
  have kp : ¬ MixedAt L k := away_from_mixed two hd he ne
    (fun eq => kne (congrArg (fun a => sign a (!v)) eq))
    (fun eq => hv (kh.symm.trans (congrArg (fun a => sign a v) eq)))
  have inSpine : spineAt M (nameAt L d (!v)) v y := by
    obtain ⟨a, ha, ax⟩ := other
    rw [pair_names d v, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact (opposite_ne v (same_axis m ax out).1).elim
    · exact ax
  have kname : nameAt L k v = nameAt L d v := side_name kh
  have fname : nameAt L f (!v) = nameAt L d (!v) := side_name fh
  have ks : onSpine M R L k (!v) := (pure_sides g kp v).resolve_left fun bad =>
    by
      change spineAt M (nameAt L k v) v (coord (corner R k) v) at bad
      rw [kname] at bad
      exact opposite_ne v (same_axis m bad out).1
  have fs : onSpine M R L f v := (pure_sides g fp v).resolve_right fun bad =>
    by
      change spineAt M (nameAt L f (!v)) (!v) (coord (corner R f) (!v)) at bad
      rw [fname] at bad
      exact opposite_ne v (same_axis m inSpine bad).1
  have ea : onSpine M R L e v := (same_spine_side fe).mp fs
  have eb : onSpine M R L e (!v) := (same_spine_side ke).mp ks
  exact (g e).2 he (by cases v <;> first | exact ⟨ea, eb⟩ | exact ⟨eb, ea⟩)

end Lax610153Proofs
