import Lax610153Proofs.ListMachine
import Mathlib.Data.List.Induction

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength

theorem poly_empty {I : Type} (c : Ctx I) (A : I → Type) [∀ i, Data (A i)] :
    Poly c (fun i => (∅ : Finset (A i))) := by
  refine poly_change (poly_nil (A := A) c) fun i t h => ?_
  exact ⟨[],List.nodup_nil,fun _ => by simp,h⟩

/-- Fresh insertion prepends the new element to the represented set. -/
theorem poly_insert_new {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
    [∀ i, DecidableEq (A i)] {a : ∀ i, A i} {s : ∀ i, Finset (A i)}
    (x : Poly c a) (y : Poly c s) (ne : ∀ i, a i ∉ s i) :
    Poly c (fun i => insert (a i) (s i)) := by
  refine poly_change (poly_pair x y) ?_
  rintro i _ ⟨u,v,ha,⟨l,unique,members,code⟩,rfl⟩
  refine ⟨a i :: l,List.nodup_cons.mpr ⟨fun h => ne i ((members _).mp h),unique⟩,?_,
    ⟨u,v,ha,code,rfl⟩⟩
  intro b
  rw [List.mem_cons,Finset.mem_insert,members]

/-- Reuse the same program for the duplicate-free list in its set representation. -/
theorem poly_set_list {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
    {s : ∀ i, Finset (A i)} (h : Poly c s) :
    ∃ l : ∀ i, List (A i), Poly c l ∧ (∀ i, (l i).Nodup) ∧
      (∀ i a, a ∈ l i ↔ a ∈ s i) := by
  classical
  obtain ⟨p,k,run⟩ := h
  have read (i : I) : ∃ (l : List (A i)) (t : T), l.Nodup ∧
      (∀ a, a ∈ l ↔ a ∈ s i) ∧ seqCode l t ∧ Eval p (c.tape i) t (c.base i ^ k) := by
    obtain ⟨t,⟨l,nodup,items,code⟩,eval⟩ := run i
    exact ⟨l,t,nodup,items,code,eval⟩
  choose l t nodup items code eval using read
  exact ⟨l,⟨p,k,fun i => ⟨t i,code i,eval i⟩⟩,nodup,items⟩

/-- A set fold evaluates the insertion recurrence in the order carried
by the input representation. The invariant holds for all its prefixes. -/
theorem poly_fold_set {I : Type} {c : Ctx I} {A B : I → Type}
    [∀ i, Data (A i)] [∀ i, DecidableEq (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
    [∀ i, Data (B i)] [∀ i, Width (B i)] [∀ i, Sized (B i)]
    {s : ∀ i, Finset (A i)}
    (g : ∀ i, Finset (A i) → B i) (f : ∀ i, B i → A i → B i)
    (ls : Poly c s) (init : Poly c (fun i => g i ∅))
    (fits : ∃ k : ℕ, ∀ i u, u ⊆ s i → len (g i u) ≤ c.base i ^ k)
    (ins : ∀ i u a, u ⊆ s i → a ∈ s i → a ∉ u → g i (insert a u) = f i (g i u) a)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I}
      {b : ∀ j, B (r j)} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d b → Poly d a →
      Poly d (fun j => f (r j) (b j) (a j))) :
    Poly c (fun i => g i (s i)) := by
  obtain ⟨l,poly,nodup,items⟩ := poly_set_list ls
  have invariant (i : I) (ys : List (A i)) (unique : ys.Nodup) (within : ∀ y ∈ ys, y ∈ s i) :
      ys.foldl (f i) (g i ∅) = g i ys.toFinset := by
    induction ys using List.reverseRecOn with
    | nil => rfl
    | append_singleton rest a ih =>
      have members : ∀ y ∈ rest, y ∈ s i :=
        fun y hy => within y (List.mem_append_left _ hy)
      have sub : rest.toFinset ⊆ s i := fun _ hy => members _ (List.mem_toFinset.mp hy)
      have ha : a ∈ s i := within a (List.mem_append_right _ (by simp))
      have ne : a ∉ rest.toFinset := by
        intro old
        exact (List.nodup_append'.mp unique).2.2 (List.mem_toFinset.mp old) (by simp)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (List.nodup_append'.mp unique).1 members, List.toFinset_append,
        show ([a] : List (A i)).toFinset = {a} by simp, Finset.union_singleton, ins i _ _ sub ha ne]
  have length_fit : ∃ k : ℕ, ∀ i ys, List.IsPrefix ys (l i) →
      len (ys.foldl (f i) (g i ∅)) ≤ c.base i ^ k := by
    obtain ⟨k, bound⟩ := fits
    refine ⟨k,fun i ys pref => ?_⟩
    have fromSet : ∀ y ∈ ys, y ∈ s i := fun y hy => (items i y).mp (pref.sublist.subset hy)
    rw [invariant i ys (pref.sublist.nodup (nodup i)) fromSet]
    exact bound i _ (fun _ hy => fromSet _ (List.mem_toFinset.mp hy))
  have folded := poly_fold f poly init length_fit
    (fun ext h => step ext (fun j => (items _ _).mp (h j)))
  refine poly_congr folded fun i => ?_
  rw [invariant i (l i) (nodup i) (fun y => (items i y).mp)]
  congr 1
  ext a
  exact List.mem_toFinset.trans (items i a)

end Lax610153Proofs
