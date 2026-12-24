import Lax610153Proofs.PolyLoop
import Lax610153Proofs.PolyCounter

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength

variable {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
    [∀ i, Width (A i)] [∀ i, Sized (A i)]

/-- A uniform loop with a unary counter. Each step sees the old state,
the iteration index and the ambient input. Its size invariant only has
to hold on reachable states. -/
theorem poly_iter (s : ∀ i, ℕ → A i) {n : I → ℕ}
    (pn : Poly c n) (init : Poly c (fun i => s i 0))
    (fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ},
      Ext c d r → (∀ j, u j < n (r j)) → Poly d u →
      Poly d (fun j => s (r j) (u j)) →
      Poly d (fun j => s (r j) (u j + 1))) :
    Poly c (fun i => s i (n i)) := by
  let w := fun i j => (n i-j,j,s i j)
  have start : Poly c (fun i => w i 0) := poly_pair pn (poly_pair (poly_const c 0) init)
  have times := poly_nat_bound pn
  have small : ∃ k : ℕ, ∀ i j, j ≤ n i → len (w i j) ≤ c.base i ^ k := by
    obtain ⟨l,h⟩ := fits
    obtain ⟨k,hk⟩ := bd_add (bd_add (bd_mul (bd_const c 2) times) (bd_pow c l)) (bd_const c 4)
    refine ⟨k, fun i j hj => le_trans ?_ (hk i)⟩
    dsimp only [w]
    rw [len_pair,len_pair,len_nat,len_nat]
    have := h i j hj
    omega
  suffices last : Poly c (fun i => w i (n i)) from poly_snd (poly_snd last)
  refine poly_loop w n start times small ?_
  intro J d r u e range data
  have left := poly_fst data
  have idx : Poly d u := poly_fst (poly_snd data)
  have val := poly_snd (poly_snd data)
  refine poly_cases (poly_ne_zero left) ?_ ?_
  · intro K z a f guard
    have lt (v : K) : u (a v) < n (r (a v)) := by
      have q : n (r (a v))-u (a v) ≠ 0 := guard v
      omega
    have index := poly_pull idx f
    have update := step (u := fun v => u (a v)) (ext_trans e f) lt index (poly_pull val f)
    refine poly_congr (poly_pair (poly_bool z true) (poly_pair (poly_pred (poly_pull left f))
      (poly_pair (poly_next index) update))) (fun v => ?_)
    simp only [w,lt v,decide_true,min_eq_left (Nat.succ_le_of_lt (lt v)),Nat.sub_sub]
  · intro K z a f guard
    refine poly_congr (poly_pair (poly_bool z false) (poly_pull data f)) (fun v => ?_)
    have q : ¬n (r (a v))-u (a v) ≠ 0 := guard v
    have eq : u (a v) = n (r (a v)) := by have := range (a v); omega
    simp [eq]

end Lax610153Proofs
