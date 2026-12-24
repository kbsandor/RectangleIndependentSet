import Lax610153Proofs.WalkUpdate

namespace Lax610153Proofs
open Lax610153.Spines Lax610153.Groups Lax610153.Combs
open Lax610153.Transfer Lax610153.Copies Lax610153.Predecessor Lax610153.Subdivision
open Lax610153.Children Lax610153.TimeRanges Lax610153.Update Lax610153.Walks

variable {B : Cell} {A : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
variable {T : Source B} {H : Entry → Set ℝ} {J L : Entry × Entry → Set ℝ}
variable {ι : Type} {S : ι → Segment} {q : State ι} {d : ℕ} {R' V : Ranges}

private theorem live_stamp_eq {x y : Copy}
    (bnd : Bounded G H J L R' V) (hx : live G.U G.ports V x) (hy : live G.U G.ports V y)
    (eq : stamp V x = stamp V y) : x = y := by
  obtain ⟨⟨C, i⟩, s⟩ := x
  obtain ⟨⟨K, j⟩, t⟩ := y
  have samePanel : C = K := congrArg (fun z : Tick => z.1.1) eq
  have sameTime : s = t := congrArg (fun z : Tick => z.1.2) eq
  subst K t
  have samePort : i = j :=
    bnd.current.injective C hx.1.1 hx.1.2 hy.1.2 (congrArg Prod.snd eq)
  subst j
  rfl

theorem encoded_disjoint (step : GeometricStep S q d G T H J L) (bnd : Bounded G H J L R' V) :
    ∀ a b c, change G J R' V a b → (fresh G H L V b c ∨ fresh G H L V c b) → False := by
  rintro a b c ⟨x, y, transfer, _, target⟩ (⟨z, w, pair, hit, _⟩ | ⟨z, w, pair, _, hit⟩)
  · exact (step.exclusive _ _ _ _ transfer pair).1
      (live_stamp_eq bnd (bnd.linksIn _ _ transfer).2 (bnd.pairsIn _ _ pair).1 (target.trans hit.symm))
  · exact (step.exclusive _ _ _ _ transfer pair).2
      (live_stamp_eq bnd (bnd.linksIn _ _ transfer).2 (bnd.pairsIn _ _ pair).2 (target.trans hit.symm))

end Lax610153Proofs
