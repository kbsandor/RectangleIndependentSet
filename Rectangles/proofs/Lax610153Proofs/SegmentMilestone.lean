import Lax610153Proofs.SegmentParameters

namespace Lax610153Proofs
open Lax610153.Versions (base)

/-- An explicit upper bound at accuracy 1/(64r). It concerns the
segment dissection, before any disk or rectangle corrections. -/
def segmentBudget (r : ℕ) : ℕ :=
  let m := 16*(64*r)
  let s := 40*(64*r)
  let C := ((m*s*(base s)^m)^32)^4
  let a := 8*C^2*(64*r)
  10^100*((2^a)^2)^8

end Lax610153Proofs
