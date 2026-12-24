import Lax610153.BitStacks

namespace Lax610153Proofs

open Lax610153.BitStacks

/-- Sufficient fuel recovers the result and charge of every execution. -/
theorem execute_ok {p : Code} {s t : Config} {k : ℕ} (h : Runs p s t k)
    {fuel : ℕ} (le : k ≤ fuel) : execute fuel p s = some (t,k) := by
  induction h generalizing fuel with
  | skip s => rfl
  | push s r b =>
    cases fuel with
    | zero => omega
    | succ remaining => rfl
  | pop eq =>
    cases fuel with
    | zero => omega
    | succ remaining => simp [execute, eq]
  | @seq first next s mid out i j hFirst hNext ihFirst ihNext =>
    have firstOK := ihFirst (fuel := fuel) (by omega)
    have nextOK := ihNext (fuel := fuel-i) (by omega)
    simp [execute, firstOK, nextOK]
  | yes check hNext ihNext =>
    cases fuel with
    | zero => omega
    | succ remaining =>
      have nextOK := ihNext (fuel := remaining) (by omega)
      simp [execute, check, nextOK]
  | no check hNext ihNext =>
    cases fuel with
    | zero => omega
    | succ remaining =>
      have nextOK := ihNext (fuel := remaining) (by omega)
      simp [execute, check, nextOK]
  | stop hBody check ihBody =>
    cases fuel with
    | zero => omega
    | succ remaining =>
      have bodyOK := ihBody (fuel := remaining) (by omega)
      rw [execute, executeIteration]
      simp [bodyOK, check]
  | @more body next r test s mid step out i j k hBody check hNext hLoop ihBody ihNext ihLoop =>
    cases fuel with
    | zero => omega
    | succ remaining =>
      have bodyOK := ihBody (fuel := remaining) (by omega)
      have nextOK := ihNext (fuel := remaining-i) (by omega)
      have loopOK := ihLoop (fuel := remaining-i-j) (by omega)
      rw [execute] at loopOK
      rw [execute, executeIteration]
      simp [bodyOK, check, nextOK, loopOK]

private theorem execute_iteration_sound {body next : Code} {r : Stack} {test : Test}
    {first cont : ℕ → Config → Option (Config × ℕ)}
    (bodyOK : ∀ {fuel s t k}, first fuel s = some (t,k) → Runs body s t k ∧ k ≤ fuel)
    (nextOK : ∀ {fuel s t k}, cont fuel s = some (t,k) → Runs next s t k ∧ k ≤ fuel)
    {fuel : ℕ} {s t : Config} {k : ℕ} (result : executeIteration first cont r test fuel s = some (t,k)) :
    Runs (.iterate body r test next) s t k ∧ k ≤ fuel := by
  induction fuel using Nat.strong_induction_on generalizing s t k with
  | h fuel ih =>
    cases fuel with
    | zero => simp [executeIteration] at result
    | succ remaining =>
      rw [executeIteration] at result
      obtain ⟨⟨mid,i⟩, bodyResult, rest⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨bodyRun, bodyCost⟩ := bodyOK bodyResult
      cases check : test.check (mid r) with
      | false =>
        simp only [check, Bool.false_eq_true, if_false] at rest
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj rest)
        exact ⟨.stop bodyRun check, by omega⟩
      | true =>
        simp only [check, if_true] at rest
        obtain ⟨⟨step,j⟩, nextResult, rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨nextRun,nextCost⟩ := nextOK nextResult
        obtain ⟨⟨out,q⟩, loopResult, done⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨loopRun,loopCost⟩ := ih (remaining-i-j) (by omega) loopResult
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
        exact ⟨.more bodyRun check nextRun loopRun, by omega⟩

/-- Every successful interpreter return is an execution with a charge
bounded by the supplied fuel. -/
theorem execute_sound {p : Code} {s t : Config} {k fuel : ℕ}
    (result : execute fuel p s = some (t,k)) : Runs p s t k ∧ k ≤ fuel := by
  induction p generalizing s t k fuel with
  | skip =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result)
    exact ⟨.skip s, Nat.zero_le _⟩
  | push r b =>
    cases fuel with
    | zero => simp [execute] at result
    | succ remaining =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result)
      exact ⟨.push s r b, by omega⟩
  | pop r =>
    cases fuel with
    | zero => simp [execute] at result
    | succ remaining =>
      cases top : s r with
      | nil => simp [execute, top] at result
      | cons b tail =>
        simp only [execute, top, Option.some.injEq, Prod.mk.injEq] at result
        obtain ⟨rfl,rfl⟩ := result
        exact ⟨.pop top, by omega⟩
  | seq first next ihFirst ihNext =>
    rw [execute] at result
    obtain ⟨⟨mid,i⟩, evalFirst, rest⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨⟨out,j⟩, evalNext, done⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨firstRun,firstTime⟩ := ihFirst evalFirst
    obtain ⟨nextRun,nextTime⟩ := ihNext evalNext
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
    exact ⟨.seq firstRun nextRun, by omega⟩
  | branch r test yes no ihYes ihNo =>
    cases fuel with
    | zero => simp [execute] at result
    | succ remaining =>
      cases check : test.check (s r) with
      | false =>
        simp only [execute, check, Bool.false_eq_true, if_false] at result
        obtain ⟨⟨out,i⟩, selected, done⟩ := Option.bind_eq_some_iff.mp result
        obtain ⟨run,cost⟩ := ihNo selected
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
        exact ⟨.no check run, by omega⟩
      | true =>
        simp only [execute, check, if_true] at result
        obtain ⟨⟨out,i⟩, selected, done⟩ := Option.bind_eq_some_iff.mp result
        obtain ⟨run,cost⟩ := ihYes selected
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
        exact ⟨.yes check run, by omega⟩
  | iterate body r test next ihBody ihNext =>
    exact execute_iteration_sound ihBody ihNext result

end Lax610153Proofs
