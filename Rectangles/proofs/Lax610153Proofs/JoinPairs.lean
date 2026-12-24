import Lax610153Proofs.ProjectWalks

namespace Lax610153Proofs
open Lax610153.Copies Lax610153.TimeRanges Lax610153.Walks

variable {P F E : Lax610153.Walks.System} {x y a b : Tick}
theorem join_pairs (h : PartialMatching F) (e : PartialMatching E)
    (sides : ∀ a b c, E a b → E c a → False)
    (dis : ∀ a b d, F a b → (E b d ∨ E d b) → False)
    (old : Paired P) : Paired (joined F P E) := by
  have rev (a b) (k : joined F P E a b) : joined F P E b a := by
    rcases k with ⟨x,y,hx,hy,hp⟩ | f | f
    · exact Or.inl ⟨y,x,hy,hx,old.reverse _ _ hp⟩
    · exact Or.inr (Or.inr f)
    · exact Or.inr (Or.inl f)
  have one (a b c) (k : joined F P E a b) (l : joined F P E a c) : b = c := by
    rcases k with ⟨x,y,hx,hy,hp⟩ | f <;> rcases l with ⟨u,v,hu,hv,hq⟩ | g
    · have eq := h.2 _ _ _ hx hu
      subst u
      have eq := old.matching.1 _ _ _ hp hq
      subst v
      exact h.1 _ _ _ hy hv
    · exact (dis _ _ _ hx g).elim
    · exact (dis _ _ _ hu f).elim
    · rcases f with f | f <;> rcases g with g | g
      · exact e.1 _ _ _ f g
      · exact (sides _ _ _ f g).elim
      · exact (sides _ _ _ g f).elim
      · exact e.2 _ _ _ f g
  refine ⟨rev,⟨one,fun a b c k l => one a b c (rev b a k) (rev c a l)⟩,?_⟩
  rintro a (⟨x,y,hx,hy,hp⟩ | f | f)
  · have eq := h.2 _ _ _ hx hy
    subst y
    exact old.different x hp
  · exact sides _ _ _ f f
  · exact sides _ _ _ f f

theorem moved_matching (h : PartialMatching F) (old : Paired P) :
    Paired (moved F P) := by
  let E : Lax610153.Walks.System := fun _ _ => False
  have j : Paired (joined F P E) := join_pairs h
    ⟨fun _ _ _ p => p.elim,fun _ _ _ p => p.elim⟩
    (fun _ _ _ p => p.elim) (fun _ _ _ _ p => p.elim id id) old
  have eq : joined F P E = moved F P := by
    funext a b
    simp [joined,E]
  exact eq ▸ j

end Lax610153Proofs
