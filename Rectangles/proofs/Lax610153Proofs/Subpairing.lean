import Lax610153.Walks

namespace Lax610153Proofs
open Lax610153.Walks

theorem joined_sub {F O E U K : System} (h : Paired (joined F O E)) (old : Paired U)
    (sub : ∀ a b, U a b → O a b) (fresh : ∀ a b, K a b → E a b) :
    Paired (joined F U K) ∧ (∀ a b, joined F U K a b → joined F O E a b) := by
  have included : ∀ a b, joined F U K a b → joined F O E a b := by
    rintro a b (⟨x, y, xa, yb, xy⟩ | ab | ba)
    · exact Or.inl ⟨x, y, xa, yb, sub x y xy⟩
    · exact Or.inr (Or.inl (fresh a b ab))
    · exact Or.inr (Or.inr (fresh b a ba))
  refine ⟨⟨?_, ?_, ?_⟩, included⟩
  · rintro a b (⟨x, y, xa, yb, xy⟩ | ab | ba)
    · exact Or.inl ⟨y, x, yb, xa, old.reverse x y xy⟩
    · exact Or.inr (Or.inr ab)
    · exact Or.inr (Or.inl ba)
  · exact ⟨fun a b c ab ac => h.matching.1 a b c (included a b ab) (included a c ac),
      fun a b c ba ca => h.matching.2 a b c (included b a ba) (included c a ca)⟩
  · exact fun a aa => h.different a (included a a aa)

end Lax610153Proofs
