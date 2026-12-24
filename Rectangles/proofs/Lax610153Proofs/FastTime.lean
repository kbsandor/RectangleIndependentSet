import Lax610153.FastTime
import Lax610153Proofs.MainTheorem

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
open Lax610153.BitStacks Lax610153.Ranking Lax610153.Definitions
open Lax610153.BinaryTime Lax610153.WeightedAlgorithm
open Lax610153.GridDescriptions Lax610153.DynamicProgram Lax610153.Tabulation

theorem capped_table_select_eq {n : ℕ} (W : ℕ) (a : Bool) (B : Fin n → Box ℚ)
    (w : Fin n → ℚ) :
    Lax610153.FastTime.select W a B w =
      let R := rankBox a B
      run (enumerate R W) W (graph R) (cleared w) := by
  by_cases h : n < W
  · simp only [Lax610153.FastTime.select,run,if_pos h]
  · simp only [Lax610153.FastTime.select,if_neg h]

section Abstract

variable {I : Type} {c : Ctx I} {n W : I → ℕ} {a : I → Bool}
    {w : ∀ i, Fin (n i) → ℚ} {B : ∀ i, Fin (n i) → Box ℚ}

theorem capped_table_time_of_ranked_proper (h : Poly c (fun i =>
    (n i,a i,min (n i+1) (W i),List.ofFn (fun j => (B i j,w i j)))))
    (properR : ∀ i j, proper (rankBox (a i) (B i) j)) (nn : ∀ i j, 0 ≤ w i j)
    (large : ∀ i, 2 ≤ W i) (capacity : ∀ i, W i ≤ n i → n i ^ W i ≤ c.base i) :
    Scaled c (fun i => scans (n i) (W i)) (fun i =>
      Lax610153.FastTime.select (W i) (a i) (B i) (w i)) := by
  have rows : Access c (fun i j => (B i j,w i j)) :=
    poly_array (f:=fun i j => (B i j,w i j)) (poly_snd (poly_snd (poly_snd h)))
  have result := prepared_time_of_ranked_proper (B:=B) (v:=w) (poly_fst h)
    (poly_fst (poly_snd (poly_snd h))) (poly_fst (poly_snd h))
    (fun e x => poly_fst (rows e x)) (fun e x => poly_snd (rows e x))
    properR nn large capacity
  exact scaled_same result (fun i => (capped_table_select_eq _ _ _ _).symm)

theorem capped_table_time (h : Poly c (fun i =>
    (n i,a i,min (n i+1) (W i),List.ofFn (fun j => (B i j,w i j)))))
    (properB : ∀ i j, proper (B i j)) (nn : ∀ i j, 0 ≤ w i j)
    (large : ∀ i, 2 ≤ W i) (capacity : ∀ i, W i ≤ n i → n i ^ W i ≤ c.base i) :
    Scaled c (fun i => scans (n i) (W i)) (fun i =>
      Lax610153.FastTime.select (W i) (a i) (B i) (w i)) :=
  capped_table_time_of_ranked_proper h
    (fun i => rank_proper (a i) (B i) (properB i)) nn large capacity

end Abstract

private theorem capped_input_code {n : ℕ} (W : ℕ) (a : Bool) (B : Fin n → Box ℚ)
    (w : Fin n → ℚ) :
    Rep (n,a,min (n+1) W,List.ofFn (fun i => (B i,w i))) (Lax610153.FastTime.input W a B w) :=
  ⟨_,_,rfl,⟨_,_,rfl,⟨_,_,rfl,rows_code _,rfl⟩,rfl⟩,rfl⟩

theorem capped_input_size {n : ℕ} (W : ℕ) (a : Bool) (B : Fin n → Box ℚ)
    (w : Fin n → ℚ) :
    size (Lax610153.FastTime.input W a B w) ≤ 9 * Lax610153.FastTime.inputLength W B w := by
  simp only [Lax610153.FastTime.input,Lax610153.FastTime.inputLength,
    Lax610153.MainTime.instanceLength,size,unary_size]
  have ha := flag_size a
  have h := size_rows (List.ofFn (fun i => (B i,w i)))
  rw [List.length_ofFn] at h
  omega

private structure CappedInstance where
  n : ℕ
  budget : ℕ
  touch : Bool
  boxes : Fin n → Box ℚ
  weights : Fin n → ℚ
  large : 2 ≤ budget
  valid : ∀ i, proper (boxes i)
  nonneg : ∀ i, 0 ≤ weights i

private def CappedInstance.length (i : CappedInstance) :=
  Lax610153.FastTime.inputLength i.budget i.boxes i.weights

private def CappedInstance.tape (i : CappedInstance) :=
  Lax610153.FastTime.input i.budget i.touch i.boxes i.weights

private def cappedContext : Ctx CappedInstance where
  base := fun i => base i.n i.budget i.length
  tape := CappedInstance.tape
  two i := le_trans (Nat.le_add_left 2 i.length) (base_large _ _ _ i.large)
  fits := by
    refine ⟨5,fun i => ?_⟩
    let b := base i.n i.budget i.length
    have small : i.length + 2 ≤ b := base_large _ _ _ i.large
    refine (capped_input_size _ _ _ _).trans ?_
    change 9 * i.length ≤ b ^ 5
    rw [show (5 : ℕ) = 4+1 by rfl,pow_succ]
    exact Nat.mul_le_mul (by have := Nat.pow_le_pow_left (by omega : 2 ≤ b) 4; omega) (by omega)

private theorem capped_uniform_time :
    ∃ (p : Prog) (k : ℕ), ∀ i : CappedInstance, ∃ y,
      Rep (Lax610153.FastTime.select i.budget i.touch i.boxes i.weights) y ∧
        Eval p i.tape y (scans i.n i.budget * base i.n i.budget i.length ^ k) := by
  have read : Poly cappedContext (fun i =>
      (i.n,i.touch,min (i.n+1) i.budget,List.ofFn (fun j => (i.boxes j,i.weights j)))) := by
    apply poly_change (poly_tape cappedContext)
    intro i t h
    change i.tape = t at h
    subst t
    exact capped_input_code _ _ _ _
  exact capped_table_time (B:=CappedInstance.boxes) (w:=CappedInstance.weights) read
    CappedInstance.valid CappedInstance.nonneg CappedInstance.large (fun i h => base_room _ _ _ h)

/-- One stack program takes a capped boundary budget as an extra unary
field and returns the table answer or exhaustively optimizes the small input. -/
theorem capped_rectangle_table_machine :
    ∃ (p : Lax610153.BitStacks.Code) (d : ℕ), 0 < d ∧
      ∀ {n : ℕ} (W : ℕ) (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      2 ≤ W → (∀ i, proper (B i)) → (∀ i, 0 ≤ w i) →
      let N := Lax610153.FastTime.inputLength W B w
      let fuel := Lax610153.BinaryTime.allowance d n W N
      ∃ y t, Rep (Lax610153.FastTime.select W a B w) y ∧
        execute fuel p (initial (bits (Lax610153.FastTime.input W a B w))) =
          some (initial (bits y),t) ∧ t ≤ fuel := by
  obtain ⟨p,k,eval⟩ := capped_uniform_time
  refine ⟨compile p,k+6,by omega,?_⟩
  intro n W a B w large ok nn N fuel
  obtain ⟨y,rep,code⟩ := eval ⟨n,W,a,B,w,large,ok,nn⟩
  obtain ⟨t,time,exec⟩ := stack_compile code
  have fit : t ≤ fuel := time.trans (absorb_compile n W N k large)
  exact ⟨y,t,rep,execute_ok exec fit,fit⟩

end Lax610153Proofs
