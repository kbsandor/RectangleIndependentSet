import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
---
title: A finite graph specified by a list of links
type: definition
---
A link joins its two endpoints if both are in the vertex set.
Multiple links between two vertices produce one edge.
-/
namespace Lax610153.LinkGraph

def linkGraph {α β : Type} (W : Finset α) (L : Finset β) (f g : β → α) :
    SimpleGraph ↥W where
  Adj x y := x ≠ y ∧ ∃ e ∈ L, (f e = x.val ∧ g e = y.val) ∨ (f e = y.val ∧ g e = x.val)
  symm := ⟨by
    rintro x y ⟨ne,e,h,he⟩
    exact ⟨ne.symm,e,h,he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Lax610153.LinkGraph
