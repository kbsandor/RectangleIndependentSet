import Lax610153.Walks

namespace Lax610153Proofs
open Lax610153.Copies Lax610153.TimeRanges Lax610153.Walks

variable {P F E : Lax610153.Walks.System} {x y a b : Tick}
theorem other_other (a : Tick) : other (other a) = a := by simp [other]

theorem other_injective : Function.Injective other :=
  Function.LeftInverse.injective other_other

theorem journey_matching (h : PartialMatching P) (n : ℕ) :
    PartialMatching (journey P n) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ _ e f => Eq.trans (Eq.symm e) f,
      fun _ _ _ e f => Eq.trans e (Eq.symm f)⟩
  | succ n ih =>
    constructor
    · rintro a b c ⟨p,hp,u⟩ ⟨q,hq,v⟩
      have e := other_injective (h.1 a _ _ hp hq)
      subst q
      exact ih.1 p _ _ u v
    · rintro a b c ⟨p,hp,u⟩ ⟨q,hq,v⟩
      have e := ih.2 a p q u v
      subst q
      exact h.2 _ _ _ hp hq

/-- At an intermediate position, two different transferred copies
exhaust the two old choices. -/
theorem change_other (h : PartialMatching F) (c : preservesPositions F)
    (p : F x (other a)) (q : F y a) : x = other y := by
  have pos := c _ _ _ _ p q rfl
  have ne : x ≠ y := by
    rintro rfl
    have eq := congrArg Prod.snd (h.1 _ _ _ p q)
    cases a with | mk p b => cases b <;> contradiction
  refine Prod.ext pos ?_
  have nb : x.2 ≠ y.2 := fun e => ne (Prod.ext pos e)
  change x.2 = !y.2
  revert nb
  cases x.2 <;> cases y.2 <;> simp

/-- A nonempty walk has a unique old starting state and a unique old
terminal state. At the last position we transfer the arriving copy. -/
theorem project_steps (h : PartialMatching F) (c : preservesPositions F) : Projects F := by
  constructor
  intro P n
  induction n with
  | zero =>
    rintro a b ⟨p,⟨x,y,hx,hy,hp⟩,e⟩
    change p = b at e
    subst p
    refine ⟨(x,other y),⟨hx,?_,?_⟩,?_⟩
    · change F (other (other y)) _
      rwa [other_other]
    · exact ⟨other y,by rwa [other_other],rfl⟩
    · rintro ⟨u,v⟩ ⟨hu,hv,_⟩
      exact Prod.ext (h.2 _ _ _ hu hx) (other_injective (h.2 _ _ _ hv (by
        change F (other (other y)) _
        rwa [other_other])))
  | succ n ih =>
    rintro a b ⟨p,⟨x,y,hx,hy,hp⟩,path⟩
    obtain ⟨⟨u,v⟩,⟨hu,hv,walk⟩,_⟩ := ih p b path
    have e : y = other u := change_other h c hy hu
    subst y
    refine ⟨(x,v),⟨hx,hv,⟨u,hp,walk⟩⟩,?_⟩
    rintro ⟨s,t⟩ ⟨hs,ht,_⟩
    exact Prod.ext (h.2 _ _ _ hs hx) (other_injective (h.2 _ _ _ ht hv))

end Lax610153Proofs
