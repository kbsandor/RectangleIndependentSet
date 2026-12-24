import Lax610153Proofs.PolyBool
import Lax610153Proofs.PolySize

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength

variable {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]

theorem poly_nil (c : Ctx I) : Poly c (fun i => ([] : List (A i))) :=
  poly_change (poly_z c) (fun _ _ rep => (show T.z = _ from rep).symm)

theorem poly_cons {a : ∀ i, A i} {l : ∀ i, List (A i)} (ha : Poly c a) (hl : Poly c l) :
    Poly c (fun i => a i :: l i) :=
  poly_change (poly_pair ha hl) (fun _ _ rep => rep)

theorem poly_uncons {a : ∀ i, A i} {l : ∀ i, List (A i)}
    (h : Poly c (fun i => a i :: l i)) : Poly c (fun i => (a i,l i)) :=
  poly_change h (fun _ _ rep => rep)

theorem poly_list_nonempty {l : ∀ i, List (A i)} (h : Poly c l) :
    Poly c (fun i => !(l i).isEmpty) := by
  classical
  obtain ⟨p, k, eval⟩ := h
  let tree (i : I) := (eval i).choose
  have compute : Poly c tree :=
    ⟨p,k,fun i => ⟨tree i,rfl,(eval i).choose_spec.2⟩⟩
  refine poly_congr (poly_tag compute) fun i => ?_
  have rep : seqCode (l i) (tree i) := (eval i).choose_spec.1
  cases eq : l i with
  | nil =>
    rw [eq] at rep
    change tree i = .z at rep
    simp [rep]
  | cons a rest =>
    rw [eq] at rep
    obtain ⟨x,y,_,_,fork⟩ := rep
    simp [fork]

theorem len_list_cons {A : Type} [Width A] (a : A) (l : List A) :
    len (a::l) = 1 + len a + len l := by
  change 1 + ((a::l).map fun x => 1 + len x).sum =
    1 + len a + (1 + (l.map fun x => 1 + len x).sum)
  simp only [List.map_cons, List.sum_cons]
  omega

theorem list_length_le_len {A : Type} [Width A] (l : List A) : l.length ≤ len l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [len_list_cons, List.length_cons]
    omega

theorem len_list_sublist {A : Type} [Width A] {l r : List A} (sub : List.Sublist l r) : len l ≤ len r := by
  induction sub with
  | slnil => exact le_rfl
  | cons a _ ih => rw [len_list_cons]; omega
  | cons_cons a _ ih => rw [len_list_cons, len_list_cons]; omega

end Lax610153Proofs
