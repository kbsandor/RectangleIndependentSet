import Lax610153.TimeRanges
import Lax610153Proofs.PairingTheorem

namespace Lax610153Proofs
open Lax610153.Extensions Lax610153.Groups Lax610153.Copies Lax610153.TimeRanges

variable {U V : Set (Set Cell)} {P Q : Set Cell → Set Rod} {R T : Ranges}
variable {f : Copy → Copy → Prop}

private theorem stamp_live_inj {U : Set (Set Cell)} {P : Set Cell → Set Rod} {R : Ranges}
    (index : ∀ C ∈ U, Set.InjOn (fun i => R.index (C, i)) (P C)) :
    Set.InjOn (stamp R) {x | live U P R x} := by
  rintro ⟨⟨C, i⟩, t⟩ hx ⟨⟨K, j⟩, u⟩ hy eq
  have cells : C = K := congrArg (fun z : Tick => z.1.1) eq
  have times : t = u := congrArg (fun z : Tick => z.1.2) eq
  subst K
  subst u
  have rods : i = j := index C hx.1.1 hx.1.2 hy.1.2 (congrArg Prod.snd eq)
  subst j
  rfl

theorem stamp_matching (a : ∀ C ∈ U, Set.InjOn (fun i => R.index (C, i)) (P C))
    (b : ∀ C ∈ V, Set.InjOn (fun i => T.index (C, i)) (Q C))
    (inRange : ∀ x y, f x y → live U P R x ∧ live V Q T y)
    (matchCopies : PartialMatching f) : PartialMatching (encode R T f) := by
  constructor
  · intro p q r hpq hpr
    obtain ⟨x, y, hxy, xp, yq⟩ := hpq
    obtain ⟨z, w, hzw, zp, wr⟩ := hpr
    have same := stamp_live_inj a (inRange x y hxy).1 (inRange z w hzw).1 (xp.trans zp.symm)
    subst z
    have eq := matchCopies.1 x y w hxy hzw
    exact yq.symm.trans ((congrArg (stamp T) eq).trans wr)
  · intro p q r hqp hrp
    obtain ⟨x, y, hxy, xq, yp⟩ := hqp
    obtain ⟨z, w, hzw, zr, wp⟩ := hrp
    have same := stamp_live_inj b (inRange x y hxy).2 (inRange z w hzw).2 (yp.trans wp.symm)
    subst w
    have eq := matchCopies.2 y x z hxy hzw
    exact xq.symm.trans ((congrArg (stamp R) eq).trans zr)

theorem stamp_coherent (R T : Ranges) (h : Coherent f) : preservesPositions (encode R T f) := by
  intro p q r s hpq hrs qs
  obtain ⟨x, y, hxy, xp, yq⟩ := hpq
  obtain ⟨z, w, hzw, zr, ws⟩ := hrs
  have same : position y = position w :=
    (congrArg Prod.fst yq).trans (qs.trans (congrArg Prod.fst ws).symm)
  exact (congrArg Prod.fst xp).symm.trans ((h x y z w hxy hzw same).trans (congrArg Prod.fst zr))

theorem no_dummy (inRange : ∀ x y, f x y → live U P R x ∧ live V Q T y) {a b : Tick}
    (h : encode R T f a b) : ¬dummy P R a ∧ ¬dummy Q T b := by
  obtain ⟨x, y, hxy, rfl, rfl⟩ := h
  obtain ⟨hx, hy⟩ := inRange x y hxy
  exact ⟨fun no => no ⟨x.1.2, hx.1.2, rfl⟩, fun no => no ⟨y.1.2, hy.1.2, rfl⟩⟩

end Lax610153Proofs
