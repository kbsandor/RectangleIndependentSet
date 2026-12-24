import Lax610153.BinaryTime
import Lax610153Proofs.RecordFields

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing

open Lax610153.Ranking Lax610153.BinaryTime
variable {n : ℕ}

theorem rat_code (x : ℚ) : Rep x (encodeRat x) :=
  ⟨_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,rfl⟩

theorem box_code (b : Box ℚ) : Rep b (encodeBox b) :=
  ⟨_,_,rat_code _,⟨_,_,rat_code _,⟨_,_,rat_code _,rat_code _,rfl⟩,rfl⟩,rfl⟩

theorem rows_code (l : List (Box ℚ × ℚ)) : Rep l (encodeRows l) := by
  induction l with
  | nil => exact rfl
  | cons p l ih =>
    exact ⟨_,_,⟨_,_,box_code _,rat_code _,rfl⟩,ih,rfl⟩

theorem input_code (ε : ℚ) (a : Bool) (B : Fin n → Box ℚ) (v : Fin n → ℚ) :
    Rep (n,a,ε,List.ofFn (fun i => (B i,v i))) (input ε a B v) :=
  ⟨_,_,rfl,⟨_,_,rfl,⟨_,_,rat_code _,rows_code _,rfl⟩,rfl⟩,rfl⟩

theorem size_rat (x : ℚ) : size (encodeRat x) ≤ 8 * ratBits x := by
  simp only [encodeRat,size,ratBits]
  have := flag_size (decide (x.num < 0))
  have := binary_size x.num.natAbs
  have := binary_size x.den
  omega

theorem size_rows (l : List (Box ℚ × ℚ)) :
    size (encodeRows l) ≤ 1 + 5*l.length + 8*(l.map rowBits).sum := by
  induction l with
  | nil => simp [encodeRows,size]
  | cons p l ih =>
    rcases p with ⟨b,x⟩
    simp only [encodeRows,size,encodeBox,List.length_cons,List.map_cons,List.sum_cons,rowBits]
    have := size_rat b.x.lo
    have := size_rat b.x.hi
    have := size_rat b.y.lo
    have := size_rat b.y.hi
    have := size_rat x
    omega

theorem size_input (ε : ℚ) (a : Bool) (B : Fin n → Box ℚ) (v : Fin n → ℚ) :
    size (input ε a B v) ≤ 8 * inputLength ε B v := by
  simp only [input,size,inputLength,unary_size]
  have := size_rat ε
  have := flag_size a
  have h := size_rows (List.ofFn (fun i => (B i,v i)))
  rw [List.length_ofFn] at h
  omega

end Lax610153Proofs
