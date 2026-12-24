import Lax610153Proofs.MateCore
import Lax610153Proofs.MateRestrict
import Lax610153Proofs.MateCycleWalk

namespace Lax610153Proofs.MateRound

open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Groups Lax610153.Predecessor Lax610153.Bands
open Lax610153.Versions (Record)
open Lax610153.Strips Lax610153.CyclicStrip Lax610153.StripFamily
open Lax610153.Returns
open Lax610153Proofs.MateWalk

variable {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s}
variable {P Q E : System} {D : Set Tick} {W : Set Strip}
variable {C : Strip → Cycle s} {J : Strip → Set (Set Tick)}

/-- Only nonempty cores become stored rings. -/
def stored (W : Set Strip) (C : Strip → Cycle s) : Set (Cycle s) :=
  C '' {u ∈ W | (C u).base.Nonempty}

private theorem core_internal {u : Strip} {c : Cycle s} {K : Set (Set Tick)}
    (path : Path P u) (h : Core u Q c K) :
    ∀ x ∈ c.base, ∀ i, i+1 < c.len → P (c.row i x) (other (c.row (i+1) x)) := by
  intro x hx i hi
  rw [h.rows,h.rows]
  rw [h.len] at hi
  exact (path.trace x (h.sub hx)).1 i (by omega)

private theorem core_arc {u : Strip} {c : Cycle s} {K : Set (Set Tick)}
    (path : Path P u) (h : Core u Q c K) {a b : Tick} (edge : arc c c.base a b) :
    P a b ∨ Q a b := by
  obtain ⟨x,hx,i,hi,y,hy,j,hj,go,rfl,rfl⟩ := edge
  rcases go with ⟨within,rfl,rfl⟩ | ⟨last,read,rfl⟩
  · exact Or.inl (core_internal path h y hy i within)
  · have final : i = u.len := by rw [h.len] at last; omega
    rw [h.rows,h.rows,final,path.beginAt y (h.sub hy)]
    exact Or.inr (h.step x hx y hy read)

theorem stored_edges (til : Tiling D P W) (pair : Paired P) (pairQ : Paired Q)
    (core : ∀ u ∈ W, Core u Q (C u) (J u)) :
    ∀ c ∈ stored W C, ∀ x y, edges c c.base x y → P x y ∨ Q x y := by
  rintro c ⟨u,⟨hu,ne⟩,rfl⟩ x y (forward | backward)
  · exact core_arc (til.valid u hu) (core u hu) forward
  · exact (core_arc (til.valid u hu) (core u hu) backward).imp
      (pair.reverse _ _) (pairQ.reverse _ _)

theorem stored_rings (til : Tiling D P W) (sub : D ⊆ states r)
    (old : ∀ x y, P x y → r.P x y) (fresh : ∀ x y, Q x y → r.P x y)
    (core : ∀ u ∈ W, Core u Q (C u) (J u)) :
    Rings r (stored W C) ∧ (stored W C).ncard ≤ W.ncard := by
  have finite : {u ∈ W | (C u).base.Nonempty}.Finite :=
    til.finite.subset (fun _ h => h.1)
  refine ⟨⟨finite.image _,?_,?_,?_,?_⟩,
    (Set.ncard_image_le finite).trans (Set.ncard_le_ncard (fun _ h => h.1) til.finite)⟩
  · rintro _ ⟨u,⟨hu,ne⟩,rfl⟩
    exact (core u hu).reg ne
  · rintro _ ⟨u,⟨hu,ne⟩,rfl⟩ i hi x hx
    have h := core u hu
    rw [h.len] at hi
    rw [h.rows]
    exact sub (til.inside u hu i (by omega) ⟨x,h.sub hx,rfl⟩)
  · rintro _ ⟨u,⟨hu,ne⟩,rfl⟩ x y (forward | backward)
    · exact (core_arc (til.valid u hu) (core u hu) forward).elim (old _ _) (fresh _ _)
    · exact r.pairs.reverse _ _
        ((core_arc (til.valid u hu) (core u hu) backward).elim (old _ _) (fresh _ _))
  · rintro _ ⟨u,⟨hu,nonemptyU⟩,rfl⟩ _ ⟨v,⟨hv,nonemptyV⟩,rfl⟩ z
      ⟨x,hx,i,hi,atX⟩ ⟨y,hy,j,hj,atY⟩
    have a := core u hu
    have b := core v hv
    rw [a.len] at hi
    rw [b.len] at hj
    rw [a.rows] at atX
    rw [b.rows] at atY
    exact congrArg C (coord_eq til hu hv (a.sub hx) (b.sub hy)
      (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj) (atX.trans atY.symm)).1

private theorem internal_guard {u : Strip} {c : Cycle s} {K : Set (Set Tick)}
    (h : Core u Q c K) {t : Tick} (ht : t ∈ c.base) {i : ℕ} (hi : i < u.len) :
    guard c (u.route t i) (other (u.route t (i+1))) := by
  let z := time t
  have hit : t ∈ part c (block c.h c.num s c.shift z) :=
    ⟨ht,(block_partition_at c.shift z).1⟩
  have within : i+1 < c.len := by rw [h.len]; omega
  refine ⟨z,⟨t,ht,rfl⟩,Or.inl ⟨t,hit,i,by omega,t,hit,i+1,within,
    Or.inl ⟨within,rfl,rfl⟩,h.rows _ _,?_⟩⟩
  exact congrArg other (h.rows _ _)

/-- Every old edge touching a stored row is protected in the same
ring, including the reverse direction. -/
theorem stored_guard (til : Tiling D P W) (pair : Paired P)
    (dom : ∀ x y, P x y → x ∈ D) (core : ∀ u ∈ W, Core u Q (C u) (J u)) :
    ∀ x y, P x y → onRing (stored W C) x → ∃ c ∈ stored W C, guard c x y := by
  rintro x y edge ⟨c,hc,t,ht,i,hi,pos⟩
  obtain ⟨u,⟨hu,ne⟩,rfl⟩ := hc
  have h := core u hu
  rw [h.len] at hi
  rw [h.rows] at pos
  obtain ⟨v,hv,p,hp,j,hj,direction⟩ := MateRestrict.edge_of_tiling til pair dom edge
  refine ⟨C u,⟨u,⟨hu,ne⟩,rfl⟩,?_⟩
  rcases direction with ⟨first,last⟩ | ⟨first,last⟩
  · have joined : (u.route t i).1 = (v.route p j).1 :=
      pos.trans (congrArg Prod.fst first)
    obtain ⟨rfl,_,rfl⟩ := coord_eq til hu hv (h.sub ht) hp
      (Nat.le_of_lt_succ hi) hj.le joined
    rw [first,last]
    exact internal_guard h ht hj
  · have eq : (other (v.route p (j+1))).1 = (v.route p (j+1)).1 := rfl
    have joined : (u.route t i).1 = (v.route p (j+1)).1 :=
      pos.trans ((congrArg Prod.fst last).trans eq)
    obtain ⟨rfl,_,rfl⟩ := coord_eq til hu hv (h.sub ht) hp
      (Nat.le_of_lt_succ hi) hj joined
    rw [first,last]
    obtain ⟨z,hz,guarded⟩ := internal_guard h ht hj
    exact ⟨z,hz,guarded.symm⟩

theorem stored_walk_bound (til : Tiling D P W) (pair : Paired P)
    (core : ∀ u ∈ W, Core u Q (C u) (J u)) {b : ℕ} (bound : atMost P E b) :
    ∀ c ∈ stored W C, ∀ n a, n ≤ s*c.len → follows (edges c c.base) n a →
      (indices E a n).card ≤ s*(2*b+1) := by
  rintro _ ⟨u,⟨hu,ne⟩,rfl⟩
  have h := core u hu
  exact MateCycleWalk.cycle_walk_bound (h.reg ne) (core_internal (til.valid u hu) h) pair bound

theorem stored_outgoing (til : Tiling D P W) (core : ∀ u ∈ W, Core u Q (C u) (J u)) :
    ∀ x, onRing (stored W C) x → ∃ a b, (P a b ∨ Q a b) ∧ a.1 = x.1 := by
  rintro x ⟨_,⟨u,⟨hu,ne⟩,rfl⟩,t,ht,i,hi,pos⟩
  have h := core u hu
  rw [h.len] at hi
  rw [h.rows] at pos
  by_cases earlier : i < u.len
  · exact ⟨u.route t i,other (u.route t (i+1)),
      Or.inl (((til.valid u hu).trace t (h.sub ht)).1 i earlier),pos⟩
  · have last : i = u.len := by omega
    obtain ⟨y,hy,edge⟩ := h.outgoing t ht
    exact ⟨u.route t u.len,other y,Or.inr edge,last ▸ pos⟩

end Lax610153Proofs.MateRound
