import Lax610153Proofs.PolyCore
import Lax610153Proofs.Length
import Lax610153.Computing

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength

private structure LoopInput {I : Type} {A : I → Type} [∀ i, Data (A i)]
    (s : ∀ i, ℕ → A i) (n : I → ℕ) where
  index : I
  progress : ℕ
  within : progress ≤ n index
  tree : T
  represents : Rep (s index progress) tree

private theorem run_to_end {I : Type} {A : I → Type} [∀ i, Data (A i)]
    (s : ∀ i, ℕ → A i) (n fuel : I → ℕ) (tape : I → T) (body : Prog)
    (exec : ∀ i j, j ≤ n i → ∀ a : T, Rep (s i j) a →
      ∃ b, Rep (s i (min (j+1) (n i))) b ∧
        Eval body (.p (tape i) a) (.p (flag (decide (j < n i))) (.p (tape i) b)) (fuel i))
    (i : I) (j : ℕ) (within : j ≤ n i) (a : T) (valid : Rep (s i j) a) :
    ∃ b, Rep (s i (n i)) b ∧
      Eval (.loop body) (.p (tape i) a) (.p (tape i) b) ((n i-j+1)*(fuel i+1)) := by
  obtain ⟨next, rep, first⟩ := exec i j within a valid
  by_cases more : j < n i
  · have within' : j + 1 ≤ n i := more
    rw [min_eq_left within'] at rep
    have again : Eval body (.p (tape i) a) (.p (.p .z .z) (.p (tape i) next)) (fuel i) := by
      simpa [flag, more] using first
    obtain ⟨b, rb, rest⟩ := run_to_end s n fuel tape body exec i (j+1) within' next rep
    refine ⟨b, rb, (again.more rest).weaken (le_of_eq ?_)⟩
    calc
      fuel i + (n i-(j+1)+1)*(fuel i+1) + 1 =
          ((n i-(j+1)+1)+1)*(fuel i+1) := by
        conv => rhs; rw [Nat.add_mul, Nat.one_mul]
        omega
      _ = (n i-j+1)*(fuel i+1) := by congr 1; omega
  · have done : j = n i := by omega
    rw [min_eq_right (by omega : n i ≤ j+1)] at rep
    have last : Eval body (.p (tape i) a) (.p .z (.p (tape i) next)) (fuel i) := by
      simpa [flag, more] using first
    exact ⟨next, rep, last.stop |>.weaken (by rw [done]; simp)⟩
termination_by n i-j
decreasing_by omega

private theorem prepare_loop {I : Type} {c : Ctx I} {A : I → Type}
    [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
    (s : ∀ i, ℕ → A i) (n : I → ℕ) (init : Poly c (fun i => s i 0))
    (fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ},
      Ext c d r → (∀ j, u j ≤ n (r j)) → Poly d (fun j => s (r j) (u j)) →
      Poly d (fun j => (decide (u j < n (r j)), s (r j) (min (u j + 1) (n (r j)))))) :
    ∃ (p : Prog) (startPower bodyPower : ℕ), ∀ i, ∃ y,
      Rep (s i (n i)) y ∧ Eval p (c.tape i) (.p (c.tape i) y)
        (c.base i ^ startPower + (n i+1)*(c.base i ^ bodyPower+1) + 1) := by
  obtain ⟨statePower, stateBound⟩ := fits
  let d : Ctx (LoopInput s n) := {
    base := fun q => c.base q.index
    tape := fun q => .p (c.tape q.index) q.tree
    two := fun q => c.two q.index
    fits := by
      obtain ⟨k, bound⟩ := bd_add (bd_add (bd_const c 1) c.fits) (bd_pow c statePower)
      refine ⟨k, fun q => ?_⟩
      have h := stateBound q.index q.progress q.within
      rw [← data_size q.represents] at h
      exact (Nat.add_le_add_left h (1 + size (c.tape q.index))).trans (bound q.index) }
  have read : Poly d (fun q => (c.tape q.index, s q.index q.progress)) := by
    refine poly_change (poly_tape d) (fun q t h => ?_)
    change d.tape q = t at h
    subst t
    exact ⟨_, _, rfl, q.represents, rfl⟩
  have previous := poly_fst read
  have extend : Ext c d LoopInput.index := ⟨fun _ => rfl, previous⟩
  have advance := step (u := LoopInput.progress) extend LoopInput.within (poly_snd read)
  have arrange := poly_pair (poly_fst advance) (poly_pair previous (poly_snd advance))
  obtain ⟨body, bodyPower, execute⟩ := arrange
  let fuel := fun i => c.base i ^ bodyPower
  have advanceEval : ∀ i j, j ≤ n i → ∀ a : T, Rep (s i j) a →
      ∃ b, Rep (s i (min (j+1) (n i))) b ∧
        Eval body (.p (c.tape i) a) (.p (flag (decide (j < n i))) (.p (c.tape i) b)) (fuel i) := by
    intro i j h a ha
    obtain ⟨_, ⟨f, _, hf, ⟨t, b, ht, hb, rfl⟩, rfl⟩, exec⟩ :=
      execute (⟨i, j, h, a, ha⟩ : LoopInput s n)
    change flag (decide (j < n i)) = f at hf
    change c.tape i = t at ht
    subst f t
    exact ⟨b, hb, exec⟩
  obtain ⟨start, startPower, startEval⟩ := poly_pair (poly_tape c) init
  refine ⟨.comp start (.loop body), startPower, bodyPower, fun i => ?_⟩
  obtain ⟨_, ⟨t, a, ht, ra, rfl⟩, fromStart⟩ := startEval i
  change c.tape i = t at ht
  subst t
  obtain ⟨b, rb, toEnd⟩ :=
    run_to_end s n fuel c.tape body advanceEval i 0 (Nat.zero_le _) a ra
  exact ⟨b, rb, fromStart.comp toEnd⟩

/-- Iterate a uniform polynomial step, keeping the original tape available. -/
theorem poly_loop {I : Type} {c : Ctx I} {A : I → Type}
    [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
    (s : ∀ i, ℕ → A i) (n : I → ℕ) (init : Poly c (fun i => s i 0))
    (times : Bdd c.base n)
    (fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ},
      Ext c d r → (∀ j, u j ≤ n (r j)) → Poly d (fun j => s (r j) (u j)) →
      Poly d (fun j => (decide (u j < n (r j)), s (r j) (min (u j + 1) (n (r j)))))) :
    Poly c (fun i => s i (n i)) := by
  obtain ⟨p, startPower, bodyPower, exec⟩ := prepare_loop s n init fits step
  have loopCost := bd_mul (bd_add times (bd_const c 1))
    (bd_add (bd_pow c bodyPower) (bd_const c 1))
  have result : Poly c (fun i => (c.tape i, s i (n i))) := by
    refine poly_make p
      (bd_add (bd_add (bd_pow c startPower) loopCost) (bd_const c 1)) (fun i => ?_)
    obtain ⟨y, ry, ey⟩ := exec i
    exact ⟨_, ⟨_, _, rfl, ry, rfl⟩, ey⟩
  exact poly_snd result

/-- Projection adds at most a fixed polynomial factor to a positive scaled budget. -/
theorem scaled_snd {I : Type} {c : Ctx I} {A B : I → Type}
    [∀ i, Data (A i)] [∀ i, Data (B i)] {factor : I → ℕ} {z : ∀ i, A i × B i}
    (h : Scaled c factor z) (pos : ∀ i, 0 < factor i) :
    Scaled c factor (fun i => (z i).2) := by
  obtain ⟨p,k,exec⟩ := h
  obtain ⟨l,bound⟩ := bd_add (bd_mul (bd_const c 2) (bd_pow c k)) (bd_const c 2)
  refine ⟨.comp p .snd,l,fun i => ?_⟩
  obtain ⟨_, ⟨x,y,_,ry,rfl⟩,ev⟩ := exec i
  have output := eval_size ev
  simp only [size] at output
  refine ⟨y,ry,(ev.comp (.snd x y)).weaken ?_⟩
  calc
    factor i * c.base i ^ k + (size x + size y + 2) + 1 ≤
        factor i * (2 * c.base i ^ k) + 2 := by
      rw [Nat.mul_comm 2 (c.base i ^ k), ← Nat.mul_assoc, Nat.mul_two]
      omega
    _ ≤ factor i * (2 * c.base i ^ k) + factor i * 2 :=
      Nat.add_le_add_left (by have := pos i; omega) _
    _ = factor i * (2 * c.base i ^ k + 2) := (Nat.mul_add ..).symm
    _ ≤ factor i * c.base i ^ l := Nat.mul_le_mul_left _ (bound i)

/-- Charge the number of iterations once, outside the fixed polynomial budget. -/
theorem scaled_loop {I : Type} {c : Ctx I} {A : I → Type}
    [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
    (s : ∀ i, ℕ → A i) (n : I → ℕ) (init : Poly c (fun i => s i 0))
    (pos : ∀ i, 0 < n i)
    (fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ},
      Ext c d r → (∀ j, u j ≤ n (r j)) → Poly d (fun j => s (r j) (u j)) →
      Poly d (fun j => (decide (u j < n (r j)), s (r j) (min (u j + 1) (n (r j)))))) :
    Scaled c n (fun i => s i (n i)) := by
  obtain ⟨p, startPower, bodyPower, exec⟩ := prepare_loop s n init fits step
  have loopCost := bd_mul (bd_const c 2) (bd_add (bd_pow c bodyPower) (bd_const c 1))
  obtain ⟨k, bound⟩ := bd_add (bd_add (bd_pow c startPower) loopCost) (bd_const c 1)
  have result : Scaled c n (fun i => (c.tape i, s i (n i))) := by
    refine ⟨p,k,fun i => ?_⟩
    obtain ⟨y,ry,ev⟩ := exec i
    refine ⟨_,⟨_,_,rfl,ry,rfl⟩,ev.weaken ?_⟩
    have positive := pos i
    calc
      c.base i ^ startPower + (n i+1)*(c.base i ^ bodyPower+1) + 1 ≤
          n i * c.base i ^ startPower + (n i*2)*(c.base i ^ bodyPower+1) + n i * 1 := by
        apply Nat.add_le_add
        · apply Nat.add_le_add
          · simpa using Nat.mul_le_mul_right (c.base i ^ startPower) (Nat.one_le_of_lt positive)
          · exact Nat.mul_le_mul_right _ (by omega)
        · simpa using Nat.one_le_of_lt positive
      _ = n i * (c.base i ^ startPower + 2*(c.base i ^ bodyPower+1) + 1) := by
        simp only [Nat.mul_add, Nat.mul_assoc]
      _ ≤ n i * c.base i ^ k := Nat.mul_le_mul_left _ (bound i)
  exact scaled_snd result pos

end Lax610153Proofs
