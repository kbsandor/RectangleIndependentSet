import Lax610153.Paths
import Lax610153.PositionTests
import Lax610153Proofs.ActualTrace
import Lax610153Proofs.ProjectWalks

namespace Lax610153Proofs
open Lax610153.Walks Lax610153.Paths Lax610153.Orientation
open Lax610153.TimeRanges Lax610153.PositionTests

private theorem project_unique_source {F : Lax610153.Walks.System} (proj : Projects F)
    {x y a : Tick} (hx : F x a) (hy : F y a) : x = y := by
  have edge : moved F Eq a a := ⟨x, x, hx, hx, rfl⟩
  have walk : journey (moved F Eq) 1 a (other a) := by
    refine ⟨other a, ?_, rfl⟩
    rwa [other_other]
  obtain ⟨p, _, chooseUnique⟩ := proj.walks Eq 0 a (other a) walk
  have lift (u : Tick) (hu : F u a) :
      F (u, other u).1 a ∧ F (other (u, other u).2) (other (other a)) ∧
        journey Eq 1 (u, other u).1 (u, other u).2 := by
    refine ⟨hu, ?_, other u, ?_, rfl⟩
    · simpa only [other_other] using hu
    · exact (other_other u).symm
  exact congrArg Prod.fst ((chooseUnique (x, other x) (lift x hx)).trans
    (chooseUnique (y, other y) (lift y hy)).symm)

private theorem projected_complement {F : Lax610153.Walks.System} (proj : Projects F)
    {x y a : Tick} (hx : F x (other a)) (hy : F y a) : x = other y := by
  have edgeX : moved F Eq (other a) (other a) := ⟨x, x, hx, hx, rfl⟩
  have edgeY : moved F Eq a a := ⟨y, y, hy, hy, rfl⟩
  have walk : journey (moved F Eq) 2 (other a) (other a) := by
    refine ⟨a, edgeX, other a, ?_, rfl⟩
    rwa [other_other]
  obtain ⟨⟨u, v⟩, ⟨start, finish, lifted⟩, _⟩ := proj.walks Eq 1 (other a) (other a) walk
  have ux := project_unique_source proj start hx
  have endAt : other v = y := project_unique_source proj (by simpa only [other_other] using finish) hy
  obtain ⟨w, first, w', second, endEq⟩ := lifted
  change w' = v at endEq
  subst w'
  have uv : u = v := first.trans ((congrArg other second).trans (other_other v))
  exact ux.symm.trans (uv.trans ((other_other v).symm.trans (congrArg other endAt)))

private theorem both_transferred {F : Lax610153.Walks.System} {x a : Tick}
    (one : F x a) (two : F (other x) (other a)) : together F x.1 := by
  obtain ⟨pos, dir⟩ := x
  cases dir
  · exact ⟨a.1, (other a).2, a.2, two, one⟩
  · exact ⟨a.1, a.2, (other a).2, one, two⟩

theorem moved_interior {F P : Lax610153.Walks.System} (proj : Projects F)
    {n : ℕ} {x y : Tick} (walk : journey (moved F P) (n + 1) x y) :
    ∃ a : ℕ → Tick, follows P (n + 1) a ∧ F (a 0) x ∧ F (other (a (n + 1))) (other y) ∧
      ∀ j : ℕ, 0 < j → j ≤ n → together F (a j).1 := by
  induction n generalizing x with
  | zero =>
    obtain ⟨t, ⟨u, v, ux, vt, edge⟩, same⟩ := walk
    change t = y at same
    subst t
    let a : ℕ → Tick
      | 0 => u
      | _ + 1 => other v
    refine ⟨a, ?_, ux, ?_, ?_⟩
    · intro j hj
      have zero : j = 0 := by omega
      subst j
      change P u (other (other v))
      rwa [other_other]
    · change F (other (other v)) (other y)
      rwa [other_other]
    · intro j pos le
      exact (Nat.lt_irrefl 0 (pos.trans_le le)).elim
  | succ n ih =>
    obtain ⟨t, ⟨u, v, ux, vt, edge⟩, rest⟩ := walk
    obtain ⟨a, go, start, finish, inside⟩ := ih rest
    have same := projected_complement proj vt start
    let b : ℕ → Tick
      | 0 => u
      | j + 1 => a j
    refine ⟨b, ?_, ux, finish, ?_⟩
    · intro j hj
      cases j with
      | zero => exact same ▸ edge
      | succ j => exact go j (Nat.lt_of_succ_lt_succ hj)
    · intro j positive le
      cases j with
      | zero => exact (Nat.lt_irrefl 0 positive).elim
      | succ j =>
        change together F (a j).1
        cases j with
        | zero => exact both_transferred start (same ▸ vt)
        | succ j => exact inside (j + 1) (Nat.succ_pos j) (Nat.le_of_succ_le_succ le)

theorem moved_break {F P : Lax610153.Walks.System} (proj : Projects F) (_pair : Paired P)
    {m : ℕ} (_positive : 0 < m)
    (breaks : ∀ a : ℕ → Tick, follows P (m + 1) a →
      ∃ i : ℕ, 0 < i ∧ i ≤ m ∧ ¬together F (a i).1) :
    short (moved F P) m := by
  intro n a ha
  by_contra long
  have initial : follows (moved F P) (m + 1) a :=
    fun i hi => ha i (by omega)
  obtain ⟨b, hb, _, _, interior⟩ := moved_interior proj (follows_journey initial)
  obtain ⟨i, pos, le, separate⟩ := breaks b hb
  exact separate (interior i pos le)

end Lax610153Proofs
