import Lax610153.BitStacks

namespace Lax610153Proofs

open Lax610153.BitStacks

@[simp] theorem stack_set_same (s : Config) (r : Stack) (x : List Bool) : s.set r x r = x := by
  simp [Config.set]

@[simp] theorem stack_set_other (s : Config) (r q : Stack) (x : List Bool) (ne : q ≠ r) :
    s.set r x q = s q := by
  simp [Config.set, ne]

end Lax610153Proofs
