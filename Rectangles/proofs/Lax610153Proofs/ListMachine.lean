import Lax610153Proofs.ListMachineParts
import Lax610153Proofs.PolyLoop

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength

/-- A list fold is polynomial when each step is uniform and every prefix
accumulator fits a common polynomial bound. The loop stores only that
accumulator and the unprocessed suffix. -/
theorem poly_fold {I : Type} {c : Ctx I} {A B : I → Type}
    [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
    [∀ i, Data (B i)] [∀ i, Width (B i)] [∀ i, Sized (B i)]
    {l : ∀ i, List (A i)} {z : ∀ i, B i}
    (f : ∀ i, B i → A i → B i) (ls : Poly c l) (init : Poly c z)
    (fits : ∃ k : ℕ, ∀ i ys, List.IsPrefix ys (l i) →
      len (ys.foldl (f i) (z i)) ≤ c.base i ^ k)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I}
      {b : ∀ j, B (r j)} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ l (r j)) → Poly d b → Poly d a →
      Poly d (fun j => f (r j) (b j) (a j))) :
    Poly c (fun i => (l i).foldl (f i) (z i)) := by
  let n (i : I) := (l i).length
  let state (i : I) (u : ℕ) :=
    ((l i).drop u, ((l i).take u).foldl (f i) (z i))
  have lengthBound : Bdd c.base (fun i => len (l i)) := poly_len ls
  have times : Bdd c.base n := bd_mono lengthBound (fun i => list_length_le_len (l i))
  have initial : Poly c (fun i => state i 0) := by
    simpa [state] using poly_pair ls init
  have stateBound : ∃ k : ℕ, ∀ i u, u ≤ n i → len (state i u) ≤ c.base i ^ k := by
    obtain ⟨k,hk⟩ := fits
    obtain ⟨K,hK⟩ := bd_add (bd_add (bd_const c 1) lengthBound) (bd_pow c k)
    refine ⟨K,fun i u _ => ?_⟩
    change len ((l i).drop u, ((l i).take u).foldl (f i) (z i)) ≤ c.base i ^ K
    rw [len_pair]
    exact (Nat.add_le_add (Nat.add_le_add_left (len_list_sublist (List.drop_sublist u (l i))) 1)
      (hk i _ (List.take_prefix u (l i)))).trans (hK i)
  have run := poly_loop state n initial times stateBound ?_
  · exact poly_congr (poly_snd run) (fun i => by simp [state,n])
  · intro J d r u ext within current
    have suffix := poly_fst current
    have acc := poly_snd current
    have guard : Poly d (fun j => decide (u j < n (r j))) := by
      apply poly_congr (poly_list_nonempty suffix)
      intro j
      change (!((l (r j)).drop (u j)).isEmpty) = decide (u j < n (r j))
      by_cases active : u j < n (r j)
      · have nonempty : ((l (r j)).drop (u j)).isEmpty = false := by
          rw [List.drop_eq_getElem_cons active]
          rfl
        rw [nonempty, decide_eq_true active]
        rfl
      · have empty : (l (r j)).drop (u j) = [] :=
          List.drop_eq_nil_iff.mpr (Nat.le_of_not_gt active)
        simp [empty,active]
    refine poly_cases guard ?_ ?_
    · intro K e t ext' active
      let a (k : K) := (l (r (t k)))[u (t k)]'(active k)
      let tail (k : K) := (l (r (t k))).drop (u (t k)+1)
      have cons : Poly e (fun k => a k :: tail k) :=
        poly_congr (poly_pull suffix ext') (fun k => List.drop_eq_getElem_cons (active k))
      have split := poly_uncons cons
      have previous : Poly e (fun k => (state (r (t k)) (u (t k))).2) :=
        poly_pull (r := t) acc ext'
      have update := step (r := fun k => r (t k)) (a := a) (ext_trans ext ext')
        (fun k => List.getElem_mem (active k)) previous (poly_fst split)
      refine poly_congr (poly_pair (poly_bool e true) (poly_pair (poly_snd split) update)) ?_
      intro k
      have bound : u (t k)+1 ≤ n (r (t k)) := active k
      simp only [active k, decide_true, min_eq_left bound, state, tail]
      rw [List.take_succ_eq_append_getElem (active k), List.foldl_append]
      rfl
    · intro K e t ext' stop
      refine poly_congr (poly_pair (poly_bool e false) (poly_pull current ext')) ?_
      intro k
      have done : u (t k) = n (r (t k)) :=
        le_antisymm (within (t k)) (Nat.le_of_not_gt (stop k))
      have final : min (u (t k)+1) (n (r (t k))) = u (t k) := by omega
      simp only [stop k, decide_false, final]

end Lax610153Proofs
