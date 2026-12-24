import Lax610153.ReturnTests
import Lax610153Proofs.ProjectWalks

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Traversals Lax610153.Bands
open Lax610153.ReturnTests
open scoped Classical

variable {P E : Lax610153.Walks.System} {α : Type} {name : Edge → α}
variable {s n k : ℕ} {x y z : Edge}

theorem nearest_exists (rep : repetition P E s name y n x) :
    ∃ i e, nearest P E s name y i e := by
  have any : ∃ l : ℕ, ∃ e : Edge, repetition P E s name y l e := ⟨n, x, rep⟩
  obtain ⟨e, he⟩ := Nat.find_spec any
  exact ⟨Nat.find any, e, he, fun l u hu => Nat.find_min' any ⟨u, hu⟩⟩

theorem nearest_unique (p : Paired P) (e : Paired E) (a : nearest P E s name y n x)
    (b : nearest P E s name y k z) : n = k ∧ x = z := by
  have eq : n = k := le_antisymm (a.2 k z b.1) (b.2 n x a.1)
  subst k
  have sameAfter := (journey_matching p.matching n).2 _ _ _ a.1.2.2.2.2.2 b.1.2.2.2.2.2
  have sameEnd : x.2 = z.2 := other_injective sameAfter
  have zx : E x.1 z.2 := by
    rw [← sameEnd]
    exact a.1.2.2.1
  exact ⟨rfl, Prod.ext (e.matching.2 _ _ _ zx b.1.2.2.1) sameEnd⟩

theorem test_index_eq (p : Paired P) (e : Paired E) (a : nearest P E s name y n x) :
    let u := sample P n x
    let t := time (afterEdge x)
    testIndex P E s name y = if u.1 t = t then none else some (u.2 t) := by
  have ex : ∃ z : ℕ × Edge, nearest P E s name y z.1 z.2 := ⟨(n, x), a⟩
  obtain ⟨length, same⟩ := nearest_unique p e ex.choose_spec a
  have chosen : ex.choose = (n, x) := Prod.ext length same
  simp only [testIndex, dif_pos ex, chosen]

end Lax610153Proofs
