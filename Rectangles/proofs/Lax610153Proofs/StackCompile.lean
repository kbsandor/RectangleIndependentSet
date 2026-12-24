import Lax610153Proofs.StackTrees

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.BitStacks

private theorem stack_push_main (b : Bool) (tail : List Bool) :
    Runs (.push .main b) (initial tail) (initial (b :: tail)) 1 := by
  simpa [initial, mkStackConfig] using Runs.push (initial tail) .main b

private theorem stack_pop_main (b : Bool) (tail : List Bool) :
    Runs (.pop .main) (initial (b :: tail)) (initial tail) 1 := by
  simpa [initial] using
    (Runs.pop (r := .main) (s := initial (b :: tail)) (b := b) (rest := tail) rfl)

private theorem stack_fork_bits (a b : T) (tail : List Bool) :
    bits (.p a b) ++ tail = true :: (bits a ++ (bits b ++ tail)) := by
  simp [bits, List.append_assoc]

/-- The loop case retains its final zero flag until the last pop. This
allows the same loop interpretation to be used for each recursive iteration. -/
private def StackSimulation (p : Prog) (x y : T) (t : ℕ) : Prop :=
  ∀ tail : List Bool, match p with
  | .loop f => ∃ u, u+1 ≤ 64*t ∧ Runs (loopScan (compile f))
      (initial (bits x ++ tail)) (initial (false :: (bits y ++ tail))) u
  | _ => ∃ u ≤ 64*t, Runs (compile p) (initial (bits x ++ tail)) (initial (bits y ++ tail)) u

private theorem stack_simulation_run {p : Prog} {x y : T} {t : ℕ}
    (sim : StackSimulation p x y t) (tail : List Bool) :
    ∃ u ≤ 64*t, Runs (compile p) (initial (bits x ++ tail)) (initial (bits y ++ tail)) u := by
  cases p with
  | loop f =>
    obtain ⟨u, bound, run⟩ := sim tail
    exact ⟨u+1, bound, .seq run (stack_pop_main false _)⟩
  | _ => exact sim tail

private theorem stack_simulation {p : Prog} {x y : T} {t : ℕ} (eval : Eval p x y t) :
    StackSimulation p x y t := by
  induction eval with
  | skip x =>
    intro tail
    exact ⟨0, Nat.zero_le _, .skip _⟩
  | zero x =>
    intro tail
    obtain ⟨u, bound, drop⟩ := stack_drop x tail
    exact ⟨u+1, by omega, .seq drop (stack_push_main false tail)⟩
  | fst a b =>
    intro tail
    obtain ⟨u, hu, swap⟩ := stack_swap a b tail
    obtain ⟨v, hv, drop⟩ := stack_drop b (bits a ++ tail)
    have pop := stack_pop_main true (bits a ++ (bits b ++ tail))
    have run := Runs.seq pop (Runs.seq swap drop)
    simp only [stack_fork_bits, compile]
    exact ⟨1+(u+v), by omega, run⟩
  | snd a b =>
    intro tail
    obtain ⟨u, hu, drop⟩ := stack_drop a (bits b ++ tail)
    have pop := stack_pop_main true (bits a ++ (bits b ++ tail))
    simp only [stack_fork_bits, compile]
    exact ⟨1+u, by omega, .seq pop drop⟩
  | @comp f g x y out i j evalF evalG simF simG =>
    intro tail
    obtain ⟨u, hu, runF⟩ := stack_simulation_run simF tail
    obtain ⟨v, hv, runG⟩ := stack_simulation_run simG tail
    exact ⟨u+v, by omega, .seq runF runG⟩
  | @pair f g x a b i j evalF evalG simF simG =>
    intro tail
    obtain ⟨u, hu, copy⟩ := stack_copy x tail
    obtain ⟨v, hv, runF⟩ := stack_simulation_run simF (bits x ++ tail)
    obtain ⟨w, hw, swapAX⟩ := stack_swap a x tail
    obtain ⟨z, hz, runG⟩ := stack_simulation_run simG (bits a ++ tail)
    obtain ⟨q, hq, swapBA⟩ := stack_swap b a tail
    have finish := stack_push_main true (bits a ++ (bits b ++ tail))
    simp only [stack_fork_bits, compile]
    exact ⟨u+(v+(w+(z+(q+1)))), by omega,
      .seq copy (.seq runF (.seq swapAX (.seq runG (.seq swapBA finish))))⟩
  | @yes c y n x a b out i j evalC evalY simC simY =>
    intro tail
    obtain ⟨u, hu, copy⟩ := stack_copy x tail
    obtain ⟨v, hv, runC⟩ := stack_simulation_run simC (bits x ++ tail)
    obtain ⟨w, hw, drop⟩ := stack_drop (.p a b) (bits x ++ tail)
    obtain ⟨z, hz, runY⟩ := stack_simulation_run simY tail
    have check : Test.topTrue.check (initial (bits (.p a b) ++ (bits x ++ tail)) .main) = true := rfl
    exact ⟨u+(v+(w+z+1)), by omega,
      .seq copy (.seq runC (.yes check (.seq drop runY)))⟩
  | @no c y n x out i j evalC evalN simC simN =>
    intro tail
    obtain ⟨u, hu, copy⟩ := stack_copy x tail
    obtain ⟨v, hv, runC⟩ := stack_simulation_run simC (bits x ++ tail)
    obtain ⟨w, hw, drop⟩ := stack_drop .z (bits x ++ tail)
    obtain ⟨z, hz, runN⟩ := stack_simulation_run simN tail
    have check : Test.topTrue.check (initial (bits .z ++ (bits x ++ tail)) .main) = false := rfl
    exact ⟨u+(v+(w+z+1)), by omega,
      .seq copy (.seq runC (.no check (.seq drop runN)))⟩
  | @stop f x out i evalF simF =>
    intro tail
    obtain ⟨u, hu, runF⟩ := stack_simulation_run simF tail
    have body : Runs (loopBody (compile f)) (initial (bits x ++ tail))
        (initial (false :: (bits out ++ tail))) (u+1) :=
      .seq runF (stack_pop_main true (false :: (bits out ++ tail)))
    exact ⟨u+1+1, by omega, .stop body rfl⟩
  | @more f x y out i j evalF evalLoop simF simLoop =>
    intro tail
    obtain ⟨u, hu, runF⟩ := stack_simulation_run simF tail
    obtain ⟨v, hv, runLoop⟩ := simLoop tail
    have body : Runs (loopBody (compile f)) (initial (bits x ++ tail))
        (initial (true :: false :: false :: (bits y ++ tail))) (u+1) :=
      .seq runF (stack_pop_main true (true :: false :: false :: (bits y ++ tail)))
    have stripFlag : Runs trueFlag (initial (true :: false :: false :: (bits y ++ tail)))
        (initial (bits y ++ tail)) 3 :=
      .seq (stack_pop_main true _) (.seq (stack_pop_main false _) (stack_pop_main false _))
    exact ⟨(u+1)+3+v+1, by omega, .more body rfl stripFlag runLoop⟩
  | @weaken p x y i j eval le ih =>
    intro tail
    cases p with
    | loop f =>
      obtain ⟨u, hu, run⟩ := ih tail
      exact ⟨u, by omega, run⟩
    | _ =>
      obtain ⟨u, hu, run⟩ := stack_simulation_run ih tail
      exact ⟨u, by omega, run⟩

/-- Compilation preserves the prefix result and leaves any following bits untouched. -/
theorem stack_compile_prefix {p : Prog} {x y : T} {t : ℕ} (eval : Eval p x y t)
    (tail : List Bool) :
    ∃ u ≤ 64*t, Runs (compile p) (initial (bits x ++ tail)) (initial (bits y ++ tail)) u :=
  stack_simulation_run (stack_simulation eval) tail

theorem stack_compile {p : Prog} {x y : T} {t : ℕ} (eval : Eval p x y t) :
    ∃ u ≤ 64*t, Runs (compile p) (initial (bits x)) (initial (bits y)) u := by
  simpa only [List.append_nil] using stack_compile_prefix eval []

end Lax610153Proofs
