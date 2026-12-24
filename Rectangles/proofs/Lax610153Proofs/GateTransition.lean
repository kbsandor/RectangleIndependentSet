import Lax610153.BoundaryTime
import Lax610153Proofs.PartitionFlux

namespace Lax610153Proofs
open Lax610153.CellGrid Lax610153.GridIndex Lax610153.BoundaryTime

private theorem band_zero_range (g : Gates) (t : ℝ) :
    band g t = 0 ↔ g.a ≤ t ∧ t < g.b := by
  unfold band
  split_ifs with ha hb hc hd
  · exact iff_of_false (by decide) (fun h => ha.not_ge h.1)
  · exact iff_of_true rfl ⟨le_of_not_gt ha,hb⟩
  · exact iff_of_false (by decide) (fun h => hb h.2)
  · exact iff_of_false (by decide) (fun h => hb h.2)
  · exact iff_of_false (by decide) (fun h => hb h.2)

private theorem band_one_range (g : Gates) (t : ℝ) :
    band g t = 1 ↔ g.b ≤ t ∧ t < g.c := by
  unfold band
  split_ifs with ha hb hc hd
  · exact iff_of_false (by decide) (fun h => (ha.trans g.ab).not_ge h.1)
  · exact iff_of_false (by decide) (fun h => hb.not_ge h.1)
  · exact iff_of_true rfl ⟨le_of_not_gt hb,hc⟩
  · exact iff_of_false (by decide) (fun h => hc h.2)
  · exact iff_of_false (by decide) (fun h => hc h.2)

private theorem boundary_edge_ne {W : Finset Site} {x y : Site} (h : edge W x y) : x ≠ y := by
  intro same
  subst y
  rcases h with ⟨_,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩
  · have wrong := congrArg Prod.fst eq
    change x.1 = x.1+1 at wrong
    omega
  · have wrong := congrArg Prod.fst eq
    change x.1 = x.1+1 at wrong
    omega
  · have wrong := congrArg Prod.snd eq
    change x.2 = x.2+1 at wrong
    omega
  · have wrong := congrArg Prod.snd eq
    change x.2 = x.2+1 at wrong
    omega

/-- The next boundary gate has one preceding edge crossing from the
first band to the second, and it is the only such directed edge. -/
theorem gate_transition (W : Finset Site) (τ : Site → ℝ) (g : Gates)
    (inj : ∀ x y, (∃ z, edge W x z) → (∃ z, edge W y z) → τ x = τ y → x = y)
    (order : ∀ x y, edge W x y → τ x < τ y → gap (times W τ) (τ x) (τ y))
    (two : ∀ x, (∃ y, edge W x y) → ∃ u v, u ≠ v ∧ edge W x u ∧ edge W x v)
    (a : times W τ g.a) (b : times W τ g.b) (c : times W τ g.c) (d : times W τ g.d) :
    ∃ p q, edge W p q ∧ band g (τ p) = 0 ∧ band g (τ q) = 1 ∧
      ∀ x y, edge W x y → band g (τ x) = 0 → band g (τ y) = 1 → x = p ∧ y = q := by
  obtain ⟨q,hasQ,timeQ⟩ := b
  have aq : g.a < τ q := timeQ.symm ▸ g.ab
  have qc : τ q < g.c := timeQ.symm ▸ g.bc
  obtain ⟨u,v,different,qu,qv⟩ := two q hasQ
  have hasU : ∃ y, edge W u y := ⟨q,edge_swap W q u qu⟩
  have hasV : ∃ y, edge W v y := ⟨q,edge_swap W q v qv⟩
  have oneBefore : ∃ p, edge W p q ∧ τ p < τ q := by
    by_cases earlierU : τ u < τ q
    · exact ⟨u,edge_swap W q u qu,earlierU⟩
    by_cases earlierV : τ v < τ q
    · exact ⟨v,edge_swap W q v qv,earlierV⟩
    have lateU : τ q < τ u := lt_of_le_of_ne (le_of_not_gt earlierU)
      (fun eq => boundary_edge_ne qu (inj q u hasQ hasU eq))
    have lateV : τ q < τ v := lt_of_le_of_ne (le_of_not_gt earlierV)
      (fun eq => boundary_edge_ne qv (inj q v hasQ hasV eq))
    have notInterval (s r : Site) (hqr : edge W q r)
        (low : τ q < τ s) (high : τ s < τ r) (has : ∃ z, edge W s z) : False := by
      rcases order q r hqr (low.trans high) with empty | outside
      · exact empty (τ s) ⟨s,has,rfl⟩ ⟨low,high⟩
      · exact outside g.a a (Or.inl aq)
    rcases lt_or_gt_of_ne (fun eq => different (inj u v hasU hasV eq)) with uv | vu
    · exact (notInterval u v qv lateU uv hasU).elim
    · exact (notInterval v u qu lateV vu hasV).elim
  obtain ⟨p,pq,pt⟩ := oneBefore
  have straightGap {x y : Site} (xy : edge W x y) (lt : τ x < τ y) (yd : τ y < g.d) :
      ∀ t, times W τ t → ¬ (τ x < t ∧ t < τ y) :=
    (order x y xy lt).resolve_right (fun empty => empty g.d d (Or.inr yd))
  have knownGap := (order p q pq pt).resolve_right (fun empty => empty g.c c (Or.inr qc))
  have ap : g.a ≤ τ p := by
    apply le_of_not_gt
    intro low
    exact knownGap g.a a ⟨low,aq⟩
  have knownP : band g (τ p) = 0 := (band_zero_range g _).mpr ⟨ap,pt.trans_eq timeQ⟩
  have knownQ : band g (τ q) = 1 := (band_one_range g _).mpr ⟨timeQ.ge,qc⟩
  refine ⟨p,q,pq,knownP,knownQ,?_⟩
  intro x y edgeXY first second
  obtain ⟨_,xb⟩ := (band_zero_range g _).mp first
  obtain ⟨by',yc⟩ := (band_one_range g _).mp second
  have xyGap := straightGap edgeXY (xb.trans_le by') (yc.trans g.cd)
  have yAt : τ y = g.b := le_antisymm (le_of_not_gt (fun after =>
    xyGap g.b ⟨q,hasQ,timeQ⟩ ⟨xb,after⟩)) by'
  have yEq : y = q := inj y q ⟨x,edge_swap W x y edgeXY⟩ hasQ (yAt.trans timeQ.symm)
  refine ⟨?_,yEq⟩
  by_contra different
  have both : τ x ≠ τ p :=
    fun eq => different (inj x p ⟨y,edgeXY⟩ ⟨q,pq⟩ eq)
  rcases lt_or_gt_of_ne both with left | right
  · exact xyGap (τ p) ⟨p,⟨q,pq⟩,rfl⟩ ⟨left,pt.trans_eq (timeQ.trans yAt.symm)⟩
  · exact knownGap (τ x) ⟨x,⟨y,edgeXY⟩,rfl⟩ ⟨right,xb.trans_eq timeQ.symm⟩

end Lax610153Proofs
