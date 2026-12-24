import Lax610153Proofs.SetRange
import Lax610153Proofs.ListMachineParts
import Lax610153Proofs.TestCore
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop

namespace Lax610153Proofs

open Lax610153.Computing Lax610153.CodeLength

variable {I : Type} {c : Ctx I} {n : I → ℕ} {A : I → Type}
  [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
  {f : ∀ i, Fin (n i) → A i}

private theorem array_head {B : Type} {N j : ℕ} (g : Fin N → B) (range : j < N) :
    g ⟨j,range⟩ :: (List.ofFn g).drop (j+1) = (List.ofFn g).drop j := by
  have index : j < (List.ofFn g).length := by simpa using range
  simpa using (List.cons_getElem_drop_succ (l := List.ofFn g) (h := index))

theorem poly_array (h : Poly c (fun i => List.ofFn (f i))) : Access c f := by
  intro J d r x ext index
  have rows := poly_pull h ext
  let tail (j : J) (u : ℕ) := (List.ofFn (f (r j))).drop u
  have init : Poly d (fun j => tail j 0) := rows
  have final : Poly d (fun j => tail j (x j).val) := by
    refine poly_iter tail (poly_fin_val index) init ?_ ?_
    · obtain ⟨k,hk⟩ := poly_len rows
      exact ⟨k,fun j u _ => (len_list_sublist (List.drop_sublist u (List.ofFn (f (r j))))).trans (hk j)⟩
    · intro K z a u _ early _ prev
      have range (j : K) : u j < n (r (a j)) := (early j).trans (x (a j)).isLt
      have split : Poly z (fun j => f (r (a j)) ⟨u j,range j⟩ :: tail (a j) (u j+1)) :=
        poly_congr prev (fun j => (array_head (f (r (a j))) (range j)).symm)
      exact poly_snd (poly_uncons split)
  have front : Poly d (fun j => f (r j) (x j) :: tail j ((x j).val+1)) :=
    poly_congr final (fun j => (array_head (f (r j)) (x j).isLt).symm)
  exact poly_fst (poly_uncons front)

private theorem len_list_bound {B : Type} [Width B] (l : List B) {M : ℕ}
    (small : ∀ a ∈ l, len a ≤ M) : len l ≤ 1+l.length*(1+M) := by
  induction l with
  | nil =>
    change 1 ≤ 1+0*(1+M)
    simp
  | cons a l ih =>
    have h := small a (List.mem_cons_self ..)
    have next := ih (fun x hx => small x (List.mem_cons_of_mem _ hx))
    rw [len_list_cons,List.length_cons,Nat.succ_mul]
    omega

theorem poly_tabulate (pn : Poly c n) (pf : Access c f) :
    Poly c (fun i => List.ofFn (f i)) := by
  let row (i : I) (j : ℕ) := (List.ofFn (f i)).drop (n i-j)
  have hp : ∃ k : ℕ, ∀ i a, a ∈ (Finset.univ : Finset (Fin (n i))) →
      len (f i a) ≤ c.base i ^ k := poly_member_bound f (poly_univ pn) (fun e _ x => pf e x)
  obtain ⟨k,memberLen⟩ := hp
  have space := bd_add (bd_const c 1) (bd_mul (poly_nat_bound pn) (bd_add (bd_const c 1) (bd_pow c k)))
  have init : Poly c (fun i => row i 0) :=
    poly_congr (poly_nil (A := A) c) (fun i => by simp [row])
  have final := poly_iter row pn init ?_ ?_
  · exact poly_congr final (fun i => by simp [row])
  · obtain ⟨b,hb⟩ := space
    refine ⟨b,fun i j _ => ?_⟩
    have width : ∀ a ∈ List.ofFn (f i), len a ≤ c.base i ^ k := by
      intro a mem
      obtain ⟨q,rfl⟩ := List.mem_ofFn.mp mem
      exact memberLen i q (Finset.mem_univ q)
    have maximum := len_list_bound (List.ofFn (f i)) width
    rw [List.length_ofFn] at maximum
    exact (len_list_sublist (List.drop_sublist (n i-j) (List.ofFn (f i)))).trans
      (maximum.trans (hb i))
  · intro J d r u ext early counter prev
    have range (j : J) : n (r j)-(u j+1) < n (r j) := by
      have := early j
      omega
    let index (j : J) : Fin (n (r j)) := ⟨n (r j)-(u j+1),range j⟩
    have idx : Poly d index := poly_fin (poly_sub (poly_pull pn ext) (poly_next counter))
    refine poly_congr (poly_cons (pf ext idx) prev) (fun j => ?_)
    have step : n (r j)-(u j+1)+1 = n (r j)-u j := by
      have := early j
      omega
    simpa only [row,index,step] using (array_head (f (r j)) (range j))

end Lax610153Proofs
