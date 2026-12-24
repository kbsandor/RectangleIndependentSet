import Lax610153.Records
import Lax610153Proofs.PolySize

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength

open Lax610153.Ranking Lax610153.Records
instance : Sized ℚ where
  exact_size q t h := data_size (a := ratFields q) (t := t) h

instance {A : Type} [Data A] [Width A] [Sized A] : Sized (Box A) where
  exact_size R t h := data_size (a := boxFields R) (t := t) h

variable {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
  {q : I → ℚ} {R : ∀ i, Box (A i)}

theorem poly_rat_fields (h : Poly c q) : Poly c (fun i => ratFields (q i)) :=
  poly_change h (fun _ _ v => v)
theorem poly_box_fields (h : Poly c R) : Poly c (fun i => boxFields (R i)) :=
  poly_change h (fun _ _ v => v)
theorem poly_box (h : Poly c (fun i => boxFields (R i))) : Poly c R :=
  poly_change h (fun _ _ v => v)

end Lax610153Proofs
