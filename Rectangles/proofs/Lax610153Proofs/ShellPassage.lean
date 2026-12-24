import Lax610153.ShellWindows
import Mathlib.Tactic.Linarith

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Spines Lax610153.Shells Lax610153.AxisWindows
open scoped Classical

private theorem passage_box_iff (s : Segment) (Q : Box ℝ) :
    (points s ∩ boxSet Q).Nonempty ↔
      if s.vertical then
        s.level ∈ Set.Icc Q.x.lo Q.x.hi ∧ (Set.Icc s.lo s.hi ∩ Set.Icc Q.y.lo Q.y.hi).Nonempty
      else
        s.level ∈ Set.Icc Q.y.lo Q.y.hi ∧ (Set.Icc s.lo s.hi ∩ Set.Icc Q.x.lo Q.x.hi).Nonempty := by
  cases dir : s.vertical
  · rw [show points s = Set.Icc s.lo s.hi ×ˢ {s.level} by simp [points,dir,trace]]
    simp only [Bool.false_eq_true, if_false]
    constructor
    · rintro ⟨⟨x,y⟩,⟨alongS,level⟩,inBox⟩
      obtain rfl := Set.mem_singleton_iff.mp level
      exact ⟨inBox.2, x, alongS, inBox.1⟩
    · rintro ⟨level,x,inS,inQ⟩
      exact ⟨(x,s.level), ⟨inS, rfl⟩, inQ, level⟩
  · rw [show points s = {s.level} ×ˢ Set.Icc s.lo s.hi by simp [points,dir]]
    simp only [if_true]
    constructor
    · rintro ⟨⟨x,y⟩,⟨level,alongS⟩,inBox⟩
      obtain rfl := Set.mem_singleton_iff.mp level
      exact ⟨inBox.1, y, alongS, inBox.2⟩
    · rintro ⟨level,y,inS,inQ⟩
      exact ⟨(s.level,y), ⟨rfl,inS⟩, level, inQ⟩

private theorem crossed_center (s : Segment) {Q : Box ℝ} (size : proper Q)
    (hit : (points s ∩ boxSet Q).Nonempty)
    (span : if s.vertical then s.lo ≤ Q.y.lo ∧ Q.y.hi ≤ s.hi else s.lo ≤ Q.x.lo ∧ Q.x.hi ≤ s.hi) :
    (points s ∩ points (central Q size (!s.vertical))).Nonempty := by
  have level := (passage_box_iff s Q).mp hit
  cases dir : s.vertical
  · simp only [dir, Bool.false_eq_true, if_false] at level span
    have mid : (Q.x.lo+Q.x.hi)/2 ∈ Set.Icc Q.x.lo Q.x.hi :=
      ⟨by linarith [size.1],by linarith [size.1]⟩
    rw [show points s = Set.Icc s.lo s.hi ×ˢ {s.level} by simp [points,dir,trace]]
    have center : points (central Q size true) =
        {(Q.x.lo+Q.x.hi)/2} ×ˢ Set.Icc Q.y.lo Q.y.hi := rfl
    rw [Bool.not_false, center]
    exact ⟨((Q.x.lo+Q.x.hi)/2,s.level), ⟨⟨span.1.trans mid.1,mid.2.trans span.2⟩,rfl⟩,rfl,level.1⟩
  · simp only [dir, if_true] at level span
    have mid : (Q.y.lo+Q.y.hi)/2 ∈ Set.Icc Q.y.lo Q.y.hi :=
      ⟨by linarith [size.2],by linarith [size.2]⟩
    rw [show points s = {s.level} ×ˢ Set.Icc s.lo s.hi by simp [points,dir]]
    have center : points (central Q size false) =
        Set.Icc Q.x.lo Q.x.hi ×ˢ {(Q.y.lo+Q.y.hi)/2} := rfl
    rw [Bool.not_true, center]
    exact ⟨(s.level,(Q.y.lo+Q.y.hi)/2), ⟨rfl,⟨span.1.trans mid.1,mid.2.trans span.2⟩⟩,level.1,rfl⟩

private theorem consecutive_passage {n : ℕ} (U A : Family n) (key lo hi : Fin n → ℝ)
    {level start stop : ℝ}
    (scan : ∀ i ∈ U, level ∈ Set.Icc (lo i) (hi i) ∧ key i ∈ Set.Icc start stop)
    (includeHit : ∀ i ∈ A, level ∈ Set.Icc (lo i) (hi i) → key i ∈ Set.Icc start stop → i ∈ U) :
    consecutive (active A lo hi level false) key (U ∩ A) := by
  constructor
  · intro i hiU
    obtain ⟨seen,inA⟩ := Finset.mem_inter.mp hiU
    exact Finset.mem_filter.mpr ⟨inA,(scan i seen).1⟩
  · intro i hiU j hjU k hkA low high
    obtain ⟨inA,inLevel⟩ := Finset.mem_filter.mp hkA
    have startI := (scan i (Finset.mem_inter.mp hiU).1).2.1
    have stopJ := (scan j (Finset.mem_inter.mp hjU).1).2.2
    exact Finset.mem_inter.mpr ⟨includeHit k inA inLevel ⟨startI.trans low,high.trans stopJ⟩,inA⟩

/-- A straight segment that spans all shells it meets crosses their
perpendicular representatives. Within any selected subfamily its
shells are consecutive in the closed list of that line. -/
theorem shell_passage {n : ℕ} {R : Fin n → Box ℕ} {V : Family n} {F : Region}
    {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) (s : Segment) (U : Family n) (sub : U ⊆ V)
    (meet : ∀ i ∈ V, i ∈ U ↔ (points s ∩ boxSet (Q i)).Nonempty)
    (span : ∀ i ∈ U, if s.vertical then s.lo ≤ (Q i).y.lo ∧ (Q i).y.hi ≤ s.hi
      else s.lo ≤ (Q i).x.lo ∧ (Q i).x.hi ≤ s.hi) :
    (∀ i ∈ U, (points s ∩ points (central (Q i) (h.size i) (!s.vertical))).Nonempty) ∧
    ∀ A ⊆ V, if s.vertical then
      consecutive (active A (fun i => (Q i).x.lo) (fun i => (Q i).x.hi) s.level false)
        (fun i => (Q i).y.lo) (U ∩ A)
      else
      consecutive (active A (fun i => (Q i).y.lo) (fun i => (Q i).y.hi) s.level false)
        (fun i => (Q i).x.lo) (U ∩ A) := by
  have hit (i) (hi : i ∈ U) := (meet i (sub hi)).mp hi
  refine ⟨fun i hi => crossed_center s (h.size i) (hit i hi) (span i hi),?_⟩
  intro A subA
  cases dir : s.vertical
  · simp only [if_false, Bool.false_eq_true]
    apply consecutive_passage U A (fun i => (Q i).x.lo) (fun i => (Q i).y.lo)
      (fun i => (Q i).y.hi) (start := s.lo) (stop := s.hi)
    · intro i hi
      have level := (passage_box_iff s (Q i)).mp (hit i hi)
      have covered := span i hi
      simp only [dir,Bool.false_eq_true,if_false] at level covered
      exact ⟨level.1, covered.1, (h.size i).1.le.trans covered.2⟩
    · intro i hi level atLo
      apply (meet i (subA hi)).mpr
      apply (passage_box_iff s (Q i)).mpr
      simpa only [dir,Bool.false_eq_true,if_false] using
        (show s.level ∈ Set.Icc (Q i).y.lo (Q i).y.hi ∧
          (Set.Icc s.lo s.hi ∩ Set.Icc (Q i).x.lo (Q i).x.hi).Nonempty
          from ⟨level, (Q i).x.lo, atLo, le_rfl, (h.size i).1.le⟩)
  · simp only [if_true]
    apply consecutive_passage U A (fun i => (Q i).y.lo) (fun i => (Q i).x.lo)
      (fun i => (Q i).x.hi) (start := s.lo) (stop := s.hi)
    · intro i hi
      have level := (passage_box_iff s (Q i)).mp (hit i hi)
      have covered := span i hi
      simp only [dir,if_true] at level covered
      exact ⟨level.1, covered.1, (h.size i).2.le.trans covered.2⟩
    · intro i hi level atLo
      apply (meet i (subA hi)).mpr
      apply (passage_box_iff s (Q i)).mpr
      simpa only [dir,if_true] using
        (show s.level ∈ Set.Icc (Q i).x.lo (Q i).x.hi ∧
          (Set.Icc s.lo s.hi ∩ Set.Icc (Q i).y.lo (Q i).y.hi).Nonempty
          from ⟨level, (Q i).y.lo, atLo, le_rfl, (h.size i).2.le⟩)

end Lax610153Proofs
