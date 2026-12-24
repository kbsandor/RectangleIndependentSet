import Lax610153Proofs.StackAccess

namespace Lax610153Proofs

open Lax610153.BitStacks

private theorem stack_set_empty (s : Config) {r : Stack} (empty : s r = []) :
    s.set r [] = s := by
  funext q
  by_cases eq : q = r
  · subst q
    simpa using empty.symm
  · simp [eq]

private theorem stack_set_twice (s : Config) (r : Stack) (x y : List Bool) :
    (s.set r x).set r y = s.set r y := by
  funext q
  by_cases eq : q = r <;> simp [Config.set, eq]

@[simp] theorem stack_set_main (m l r c x : List Bool) :
    (mkStackConfig m l r c).set .main x = mkStackConfig x l r c := by
  funext q
  cases q <;> rfl

@[simp] theorem stack_set_left (m l r c x : List Bool) :
    (mkStackConfig m l r c).set .left x = mkStackConfig m x r c := by
  funext q
  cases q <;> rfl

@[simp] theorem stack_set_right (m l r c x : List Bool) :
    (mkStackConfig m l r c).set .right x = mkStackConfig m l x c := by
  funext q
  cases q <;> rfl

@[simp] theorem stack_set_count (m l r c x : List Bool) :
    (mkStackConfig m l r c).set .count x = mkStackConfig m l r x := by
  funext q
  cases q <;> rfl

theorem stack_clear (r : Stack) (a : List Bool) (s : Config) (value : s r = a) :
    Runs (clear r) s (s.set r []) (2*a.length+1) := by
  induction a generalizing s with
  | nil =>
    rw [stack_set_empty s value]
    exact .stop (.skip s) (by simp [Test.check, value])
  | cons b rest ih =>
    have next := ih (s.set r rest) (stack_set_same _ _ _)
    rw [stack_set_twice] at next
    have run := Runs.more (.skip s) (test := .nonempty)
      (by simp [Test.check, value]) (.pop value) next
    have time : 2*(b :: rest).length+1 = 0+1+(2*rest.length+1)+1 := by simp; omega
    simpa only [clear, time] using run

private theorem stack_move (src dest : Stack) (s : Config) (rest : List Bool)
    (b : Bool) (value : s src = b :: rest) :
    Runs (moveBit src dest b) s ((s.set src rest).set dest (b :: (s.set src rest) dest)) 2 :=
  .seq (.pop value) (.push _ _ _)

theorem stack_flip (src dest : Stack) (ne : src ≠ dest) (a : List Bool)
    (s : Config) (value : s src = a) :
    Runs (flipStack src dest) s ((s.set src []).set dest (a.reverse ++ s dest)) (4*a.length+1) := by
  induction a generalizing s with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, stack_set_empty s value, List.length_nil,
      Nat.mul_zero, Nat.zero_add]
    have same : s.set dest (s dest) = s := by
      funext q
      by_cases eq : q = dest
      · subst q
        simp
      · simp [eq]
    rw [same]
    exact .stop (.skip s) (by simp [Test.check, value])
  | cons b rest ih =>
    let step := (s.set src rest).set dest (b :: s dest)
    have move : Runs (moveBit src dest b) s step 2 := by
      simpa only [step, stack_set_other _ _ _ _ ne.symm] using stack_move src dest s rest b value
    have decision : Runs (.branch src .topTrue (moveBit src dest true) (moveBit src dest false))
        s step 3 := by
      cases b
      · exact .no (by simp [Test.check, value]) move
      · exact .yes (by simp [Test.check, value]) move
    have next := ih step (by simp [step, ne])
    have end_state : (step.set src []).set dest (rest.reverse ++ step dest) =
        (s.set src []).set dest ((b :: rest).reverse ++ s dest) := by
      funext q
      by_cases hsrc : q = src
      · subst q
        simp [ne]
      · by_cases hdest : q = dest
        · subst q
          simp [step, List.reverse_cons, List.append_assoc]
        · simp [Config.set, hsrc, hdest, step]
    rw [end_state] at next
    have run := Runs.more (.skip s) (test := .nonempty)
      (by simp [Test.check, value]) decision next
    have time : 4*(b :: rest).length+1 = 0+3+(4*rest.length+1)+1 := by simp; omega
    simpa only [flipStack, time] using run

private theorem stack_dup_bit (b : Bool) (m l r c : List Bool) :
    Runs (dupBit b) (mkStackConfig m (b :: l) r c) (mkStackConfig (b :: m) l (b :: r) c) 3 := by
  have pop : Runs (.pop .left) (mkStackConfig m (b :: l) r c) (mkStackConfig m l r c) 1 := by
    simpa using (Runs.pop (r := .left) (s := mkStackConfig m (b :: l) r c) (b := b) (rest := l) rfl)
  have pushMain : Runs (.push .main b) (mkStackConfig m l r c) (mkStackConfig (b :: m) l r c) 1 := by
    simpa [mkStackConfig] using (Runs.push (mkStackConfig m l r c) .main b)
  have pushRight : Runs (.push .right b) (mkStackConfig (b :: m) l r c)
      (mkStackConfig (b :: m) l (b :: r) c) 1 := by
    simpa [mkStackConfig] using (Runs.push (mkStackConfig (b :: m) l r c) .right b)
  exact .seq pop (.seq pushMain pushRight)

theorem stack_dup_reverse (a m r c : List Bool) :
    Runs dupReverse (mkStackConfig m a r c) (mkStackConfig (a.reverse ++ m) [] (a.reverse ++ r) c)
      (5*a.length+1) := by
  induction a generalizing m r with
  | nil => exact .stop (.skip _) rfl
  | cons b a ih =>
    have decision : Runs (.branch .left .topTrue (dupBit true) (dupBit false))
        (mkStackConfig m (b :: a) r c) (mkStackConfig (b :: m) a (b :: r) c) 4 := by
      cases b
      · exact .no rfl (stack_dup_bit false m a r c)
      · exact .yes rfl (stack_dup_bit true m a r c)
    have run := Runs.more (.skip _) (test := .nonempty) rfl decision (ih (b :: m) (b :: r))
    simpa only [dupReverse, List.reverse_cons, List.append_assoc, List.singleton_append,
      show 5*(b :: a).length+1 = 0+4+(5*a.length+1)+1 by simp; omega] using run

end Lax610153Proofs
