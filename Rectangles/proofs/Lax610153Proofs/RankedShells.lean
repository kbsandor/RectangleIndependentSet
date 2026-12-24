import Lax610153.Shells
import Lax610153Proofs.ShellPlacement
import Lax610153Proofs.Contact
import Lax610153Proofs.Frame
import Lax610153Proofs.ComponentPieces

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.Shells Lax610153.Spines
variable {n : ℕ} {V : Family n} {B : Box ℝ} {R : Fin n → Box ℕ}
variable {Q : Fin n → Box ℝ}

/-- One simultaneous construction works for every orientation.
The given frame supplies the clearance for the simultaneous enlargement. -/
theorem make_shells (size : proper B) (rect : ∀ i, proper (R i))
    (inside : ∀ i, closed (R i) ⊆ interior (boxSet B))
    (ind : (graph R).IsIndepSet V) :
    ∃ Q, ShellFamily R V (boxSet B) Q := by
  obtain ⟨δ,pos,small,fit⟩ := shell_placement size rect inside
  let A := shellBox δ R
  have x (i) := shell_axis_inside pos i (R i).x
  have y (i) := shell_axis_inside pos i (R i).y
  have sep (i j : Fin n) (h : separatedBy (· < ·) (R i) (R j)) :
      separatedBy (· < ·) (A i) (A j) := by
    rcases h with h | h | h | h
    · exact Or.inl (shell_axis_gap pos small i j _ _ h)
    · exact Or.inr (Or.inl (shell_axis_gap pos small j i _ _ h))
    · exact Or.inr (Or.inr (Or.inl (shell_axis_gap pos small i j _ _ h)))
    exact Or.inr (Or.inr (Or.inr (shell_axis_gap pos small j i _ _ h)))
  refine ⟨A,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact ⟨(x i).1.trans ((Nat.cast_lt.mpr (rect i).1).trans (x i).2),
      (y i).1.trans ((Nat.cast_lt.mpr (rect i).2).trans (y i).2)⟩
  · intro i
    simp only [boxSet,interior_prod_eq,interior_Icc]
    intro p hp
    exact ⟨⟨(x i).1.trans_le hp.1.1,hp.1.2.trans_lt (x i).2⟩,
      ⟨(y i).1.trans_le hp.2.1,hp.2.2.trans_lt (y i).2⟩⟩
  · intro i
    simp only [boxSet,interior_prod_eq,interior_Icc]
    exact fit i
  · intro i hi j hj ne
    have apart : separatedBy (· < ·) (R i) (R j) := by
      by_contra bad
      exact ind hi hj ne ⟨ne,bad⟩
    apply Set.disjoint_left.mpr
    intro p left right
    rcases sep i j apart with h | h | h | h
    · exact (not_lt_of_ge (right.1.1.trans left.1.2)) h
    · exact (not_lt_of_ge (left.1.1.trans right.1.2)) h
    · exact (not_lt_of_ge (right.2.1.trans left.2.2)) h
    exact (not_lt_of_ge (left.2.1.trans right.2.2)) h
  · exact fun i _ j _ ne => shell_axis_generic pos small ne (R i).x (R j).x
  exact fun i _ j _ ne => shell_axis_generic pos small ne (R i).y (R j).y

theorem central_properties (Q : Box ℝ) (size : proper Q) (b : Bool) :
    points (central Q size b) ⊆ boxSet Q ∧
    heights (central Q size b) ⊆ coordinates Q.y ∧
    heights (turn (central Q size b)) ⊆ coordinates Q.x := by
  have mid (I : Interval ℝ) (h : I.lo < I.hi) : (I.lo+I.hi)/2 ∈ Set.Icc I.lo I.hi :=
    ⟨by linarith,by linarith⟩
  cases b
  · refine ⟨?_,?_,?_⟩
    · intro p hp
      exact ⟨hp.1,(show p.2 = (Q.y.lo+Q.y.hi)/2 from hp.2).symm ▸ mid Q.y size.2⟩
    · simp [heights,central,coordinates,Set.subset_def]
    simp [heights,turn,central,coordinates,Set.subset_def]
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact ⟨(show p.1 = (Q.x.lo+Q.x.hi)/2 from hp.1).symm ▸ mid Q.x size.1,hp.2⟩
  · simp [heights,central,coordinates,Set.subset_def]
  simp [heights,turn,central,coordinates,Set.subset_def]

theorem free_representatives (shell : ShellFamily R V (boxSet B) Q) (b : Fin n → Bool) :
    Free (fun i => central (Q i) (shell.size i) (b i)) V B := by
  have ok (i) := central_properties (Q i) (shell.size i) (b i)
  refine ⟨?_,?_,?_,?_⟩
  · intro i _
    have inside := shell.inside i
    simp only [boxSet,interior_prod_eq,interior_Icc] at inside
    exact (ok i).1.trans inside
  · intro i hi j hj ne
    exact (shell.separate hi hj ne).mono (ok i).1 (ok j).1
  · intro i hi j hj ne
    exact (shell.y hi hj ne).mono (ok i).2.1 (ok j).2.1
  intro i hi j hj ne
  exact (shell.x hi hj ne).mono (ok i).2.2 (ok j).2.2

/-- Both original conflict conventions induce disjoint shells for the
chosen independent witness, for any valid enclosing frame. -/
theorem ranked_shells (touch : Bool) (A : Fin n → Box ℚ) (rect : ∀ i, proper (A i))
    (ind : Independent touch A V) {F : Region} (fr : IsFrame (rankBox touch A) F) :
    ∃ Q, ShellFamily (rankBox touch A) V F Q := by
  obtain ⟨⟨B,size,rfl⟩,inside⟩ := fr
  exact make_shells size (rank_proper touch A rect) inside ((independent_iff touch A rect V).mp ind)

end Lax610153Proofs
