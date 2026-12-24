import Lax610153.BitStacks

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.BitStacks

private def direction (right : Bool) : Stack :=
  if right then .right else .left

private def shelf (right : Bool) (main output other count : List Bool) : Config :=
  if right then mkStackConfig main other output count else mkStackConfig main output other count

private theorem shelf_main (right : Bool) (m o a c : List Bool) :
    shelf right m o a c .main = m := by
  cases right <;> rfl

private theorem shelf_dest (right : Bool) (m o a c : List Bool) :
    shelf right m o a c (direction right) = o := by
  cases right <;> rfl

private theorem shelf_count (right : Bool) (m o a c : List Bool) :
    shelf right m o a c .count = c := by
  cases right <;> rfl

private theorem shelf_set_main (right : Bool) (m o a c v : List Bool) :
    (shelf right m o a c).set .main v = shelf right v o a c := by
  funext q
  cases right <;> cases q <;> rfl

private theorem shelf_set_dest (right : Bool) (m o a c v : List Bool) :
    (shelf right m o a c).set (direction right) v = shelf right m v a c := by
  funext q
  cases right <;> cases q <;> rfl

private theorem shelf_set_count (right : Bool) (m o a c v : List Bool) :
    (shelf right m o a c).set .count v = shelf right m o a v := by
  funext q
  cases right <;> cases q <;> rfl

attribute [local simp] shelf_main shelf_dest shelf_count
  shelf_set_main shelf_set_dest shelf_set_count

private theorem push_count (right : Bool) (m o a c : List Bool) :
    Runs (.push .count true) (shelf right m o a c) (shelf right m o a (true :: c)) 1 := by
  simpa using Runs.push (shelf right m o a c) .count true

private theorem move_main (right b : Bool) (m o a c : List Bool) :
    Runs (moveBit .main (direction right) b) (shelf right (b :: m) o a c)
      (shelf right m (b :: o) a c) 2 := by
  have pop : Runs (.pop .main) (shelf right (b :: m) o a c) (shelf right m o a c) 1 := by
    simpa using (Runs.pop (s := shelf right (b :: m) o a c) (r := .main)
      (b := b) (rest := m) (shelf_main ..))
  have push : Runs (.push (direction right) b) (shelf right m o a c)
      (shelf right m (b :: o) a c) 1 := by
    simpa using Runs.push (shelf right m o a c) (direction right) b
  exact Runs.seq pop push

private theorem scan_step (right b : Bool) (m o a c : List Bool) :
    Runs (scanStep (direction right)) (shelf right (b :: m) o a (true :: c))
      (shelf right m (b :: o) a (if b then true :: true :: c else c))
      (if b then 6 else 4) := by
  have pop : Runs (.pop .count) (shelf right (b :: m) o a (true :: c))
      (shelf right (b :: m) o a c) 1 := by
    simpa using (Runs.pop (s := shelf right (b :: m) o a (true :: c)) (r := .count)
      (b := true) (rest := c) (shelf_count ..))
  have test : Test.check .topTrue (shelf right (b :: m) o a c .main) = b := by
    simp [Test.check]
  have move := move_main right b m o a c
  cases b with
  | false => exact Runs.seq pop (Runs.no test move)
  | true =>
    exact Runs.seq pop (Runs.yes test
      (Runs.seq move (Runs.seq (push_count right m (true :: o) a c)
        (push_count right m (true :: o) a (true :: c)))))

private def pendingSize : List T → ℕ
  | [] => 0
  | x :: xs => size x + pendingSize xs

private theorem scan_pending (right : Bool) (pending : List T) (m o a : List Bool) :
    ∃ t ≤ 7 * pendingSize pending + 1,
      Runs (.iterate .skip .count .nonempty (scanStep (direction right)))
        (shelf right (pending.flatMap bits ++ m) o a (List.replicate pending.length true))
        (shelf right m ((pending.flatMap bits).reverse ++ o) a []) t := by
  cases pending with
  | nil =>
    refine ⟨1, by simp [pendingSize], Runs.stop (Runs.skip _) ?_⟩
    simp [Test.check]
  | cons x xs =>
    have test : Test.check .nonempty
        (shelf right ((x :: xs).flatMap bits ++ m) o a
          (List.replicate (x :: xs).length true) .count) = true := by
      simp [List.replicate_succ, Test.check]
    cases x with
    | z =>
      obtain ⟨t, bound, run⟩ := scan_pending right xs m (false :: o) a
      have step := scan_step right false (xs.flatMap bits ++ m) o a
        (List.replicate xs.length true)
      refine ⟨4 + t + 1, ?_, ?_⟩
      · simp only [pendingSize, size]
        omega
      simpa [bits, List.replicate_succ, List.reverse_cons, List.append_assoc]
        using Runs.more (Runs.skip _) test step run
    | p x y =>
      obtain ⟨t, bound, run⟩ := scan_pending right (x :: y :: xs) m (true :: o) a
      have step := scan_step right true ((x :: y :: xs).flatMap bits ++ m) o a
        (List.replicate xs.length true)
      refine ⟨6 + t + 1, ?_, ?_⟩
      · simp only [pendingSize, size] at bound ⊢
        omega
      simpa [bits, List.replicate_succ, List.reverse_cons, List.reverse_append, List.append_assoc]
        using Runs.more (Runs.skip _) test
          (by simpa [bits, List.replicate_succ, List.append_assoc] using step) run
termination_by pendingSize pending
decreasing_by all_goals (simp only [pendingSize, size]; omega)

private theorem scan_one (right : Bool) (x : T) (tail output other : List Bool) :
    ∃ t ≤ 7 * size x + 2,
      Runs (scan (direction right)) (shelf right (bits x ++ tail) output other [])
        (shelf right tail ((bits x).reverse ++ output) other []) t := by
  obtain ⟨t, bound, run⟩ := scan_pending right [x] tail output other
  refine ⟨1+t, ?_, ?_⟩
  · simp [pendingSize] at bound
    omega
  exact Runs.seq (push_count right (bits x ++ tail) output other []) (by simpa using run)

/-- Scan exactly one prefix tree onto the left stack, in reverse order. -/
theorem stack_scan_left (x : T) (tail l r : List Bool) :
    ∃ t ≤ 7 * size x + 2,
      Runs (scan .left) (mkStackConfig (bits x ++ tail) l r [])
        (mkStackConfig tail ((bits x).reverse ++ l) r []) t :=
  scan_one false x tail l r

/-- Scan exactly one prefix tree onto the right stack, in reverse order. -/
theorem stack_scan_right (x : T) (tail l r : List Bool) :
    ∃ t ≤ 7 * size x + 2,
      Runs (scan .right) (mkStackConfig (bits x ++ tail) l r [])
        (mkStackConfig tail l ((bits x).reverse ++ r) []) t :=
  scan_one true x tail r l

end Lax610153Proofs
