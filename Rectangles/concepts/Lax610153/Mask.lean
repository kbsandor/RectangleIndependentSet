import Lax610153.Definitions

/-!
---
title: Subfamilies represented by binary masks
type: definition
---
Bit `i` indicates whether index `i` belongs to the family. Bits
beyond the size of the indexed universe are ignored.
-/

namespace Lax610153.Mask

open Lax610153.Definitions

def subset (n m : ℕ) : Family n :=
  Finset.univ.filter fun i => m.testBit i.val

end Lax610153.Mask
