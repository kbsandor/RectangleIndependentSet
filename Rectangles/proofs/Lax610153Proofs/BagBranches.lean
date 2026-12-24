import Lax610153Proofs.RimSeparator
import Lax610153Proofs.BagPeeling

namespace Lax610153Proofs

open Lax610153.Definitions SimpleGraph
open scoped Classical

variable {N : Type*}

/-- A family is a union of branches at x, with arbitrary membership for
tiles represented at x itself. -/
def branch_family (T : SimpleGraph N) (rep : Region → N) (tiles A : Finset Region)
    (x : N) : Prop :=
  ∀ R ∈ tiles, ∀ Q ∈ tiles, ∀ (r : rep R ≠ x) (q : rep Q ≠ x),
    (T.induce {z | z ≠ x}).Reachable ⟨rep R,r⟩ ⟨rep Q,q⟩ → (R ∈ A ↔ Q ∈ A)

private abbrev branchEdge (T : SimpleGraph N) (x y : N) := T.deleteEdges {s(x,y)}

private theorem induced_avoids_edge {T : SimpleGraph N} {x y : N}
    {u v : {z : N | z ≠ x}}
    (path : (T.induce {z | z ≠ x}).Reachable u v) :
    (branchEdge T x y).Reachable u v := by
  obtain ⟨p⟩ := path
  let e := (SimpleGraph.Embedding.induce {z : N | z ≠ x} (G := T)).toHom
  let w := p.map e
  apply reachable_deleteEdges_iff_exists_walk.mpr
  refine ⟨w, fun used => ?_⟩
  have found := w.fst_mem_support_of_mem_edges used
  rw [show w.support = p.support.map Subtype.val from Walk.support_map e p] at found
  obtain ⟨z, _, eq⟩ := List.mem_map.mp found
  exact z.property eq

private theorem edge_side_induced {T : SimpleGraph N} (tree : T.IsTree) {x y z : N}
    (adj : T.Adj x y) (path : (branchEdge T x y).Reachable y z) :
    ∃ nz : z ≠ x, (T.induce {w | w ≠ x}).Reachable ⟨y, adj.ne.symm⟩ ⟨z, nz⟩ := by
  obtain ⟨p⟩ := path
  have bridge := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic adj)
  have avoid : x ∉ p.support := fun hit => bridge (p.takeUntil x hit).reachable.symm
  have inSet : ∀ w ∈ p.support, w ∈ {w : N | w ≠ x} := by
    intro w hw eq
    exact avoid (eq ▸ hw)
  let G := branchEdge T x y
  let I : Set N := {w | w ≠ x}
  have sub : G.induce I ≤ T.induce I := fun _ _ h => (deleteEdges_adj.mp h).1
  exact ⟨inSet _ p.end_mem_support, (p.induce I inSet).reachable.mono sub⟩

private noncomputable def sideTiles (T : SimpleGraph N) (rep : Region → N)
    (tiles : Finset Region) (x y : N) : Finset Region :=
  tiles.filter fun R => (branchEdge T x y).Reachable y (rep R)

private theorem side_family {T : SimpleGraph N} {rep : Region → N} {tiles : Finset Region}
    {x y z : N} (atEnd : z = x ∨ z = y) :
    branch_family T rep tiles (sideTiles T rep tiles x y) z := by
  intro R hR Q hQ r q path
  have join : (branchEdge T x y).Reachable (rep R) (rep Q) := by
    rcases atEnd with eq | eq
    · subst z
      exact induced_avoids_edge path
    · subst z
      have w : (branchEdge T y x).Reachable (rep R) (rep Q) := induced_avoids_edge path
      have eq : s(y,x) = s(x,y) := Sym2.eq_swap
      rwa [show branchEdge T y x = branchEdge T x y from congrArg
        (fun e : Sym2 N => T.deleteEdges {e}) eq] at w
  simp only [sideTiles, Finset.mem_filter, hR, hQ, true_and]
  exact ⟨fun hx => hx.trans join, fun hy => hy.trans join.symm⟩

private theorem side_subset {T : SimpleGraph N} (tree : T.IsTree)
    {rep : Region → N} {tiles A : Finset Region} {x y : N} (adj : T.Adj x y)
    (family : branch_family T rep tiles A x) {R : Region} (inA : R ∈ A)
    (inSide : R ∈ sideTiles T rep tiles x y) :
    sideTiles T rep tiles x y ⊆ A := by
  obtain ⟨inTiles, reach⟩ := Finset.mem_filter.mp inSide
  obtain ⟨rx, rBranch⟩ := edge_side_induced tree adj reach
  intro Q hQ
  obtain ⟨qTiles, qReach⟩ := Finset.mem_filter.mp hQ
  obtain ⟨qx, qBranch⟩ := edge_side_induced tree adj qReach
  exact (family R inTiles Q qTiles rx qx (rBranch.symm.trans qBranch)).mp inA

private theorem diff_family {T : SimpleGraph N} {rep : Region → N}
    {tiles A B : Finset Region} {x : N} (famA : branch_family T rep tiles A x)
    (famB : branch_family T rep tiles B x) : branch_family T rep tiles (A \ B) x := by
  intro R hR Q hQ r q reach
  simp only [Finset.mem_sdiff]
  exact and_congr (famA R hR Q hQ r q reach) (not_congr (famB R hR Q hQ r q reach))

private theorem singleton_family {T : SimpleGraph N} {rep : Region → N}
    {tiles : Finset Region} (a : Region) : branch_family T rep tiles {a} (rep a) := by
  intro R _ Q _ nr nq _
  simp only [Finset.mem_singleton]
  exact iff_of_false (fun eq => nr (congrArg rep eq)) (fun eq => nq (congrArg rep eq))

/-- Split a family at a bag until one tile remains in each leaf. If
the first branch toward a chosen representative contains the entire
family, move to the next bag along that path. -/
theorem bag_branches {T : SimpleGraph N} (tree : T.IsTree) (rep : Region → N)
    (tiles : Finset Region) {k : ℕ} (positive : 1 ≤ k) (nonempty : tiles.Nonempty)
    (support : ∀ x A, A ⊆ tiles → branch_family T rep tiles A x →
      SupportedTiles tiles A k) : BagPeeling tiles k tiles := by
  classical
  have solve (n : ℕ) : ∀ A : Finset Region, A.card = n → A ⊆ tiles → A.Nonempty →
      ∀ x, branch_family T rep tiles A x → BagPeeling tiles k A := by
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro A count sub someA x atX
      obtain ⟨a, ha⟩ := someA
      by_cases one : A = {a}
      · rw [one]
        exact .leaf (sub ha) ⟨{a}, Finset.singleton_subset_iff.mpr (sub ha),
          by simpa using positive, fun _ hR _ _ _ _ => Or.inl hR⟩
      have combine (z : N) (fam : branch_family T rep tiles A z)
          (U : Finset Region) (subU : U ⊆ A) (someU : U.Nonempty) (someRest : (A \ U).Nonempty)
          (atU : branch_family T rep tiles U z) : BagPeeling tiles k A := by
        have cover : U ∪ (A \ U) = A := by
          rw [Finset.union_comm, Finset.sdiff_union_of_subset subU]
        have apart : Disjoint U (A \ U) := Finset.sdiff_disjoint.symm
        have sum : U.card + (A \ U).card = n := by
          rw [← Finset.card_union_of_disjoint apart, cover, count]
        have uPos := Finset.card_pos.mpr someU
        have restPos := Finset.card_pos.mpr someRest
        have first := smaller U.card (by omega) U rfl (subU.trans sub) someU z atU
        have rest := smaller (A \ U).card (by omega) (A \ U) rfl
          (Finset.sdiff_subset.trans sub) someRest z (diff_family fam atU)
        exact cover ▸ BagPeeling.split apart (cover.symm ▸ support z A sub fam) first rest
      have descend {x z : N} (p : T.Walk x z) :
          p.IsPath → z = rep a → branch_family T rep tiles A x → BagPeeling tiles k A := by
        induction p with
        | @nil x =>
          intro _ same fam
          subst x
          have subOne : ({a} : Finset Region) ⊆ A := Finset.singleton_subset_iff.mpr ha
          have another : (A \ {a}).Nonempty := by
            by_contra! none
            have empty : A \ {a} = ∅ := none
            have cover := Finset.sdiff_union_of_subset subOne
            rw [empty, Finset.empty_union] at cover
            exact one cover.symm
          exact combine (rep a) fam {a} subOne (Finset.singleton_nonempty a) another (singleton_family a)
        | @cons x y z adj p next =>
          intro valid finish fam
          obtain ⟨simple, avoids⟩ := (Walk.cons_isPath_iff adj p).mp valid
          have side : (branchEdge T x y).Reachable y z :=
            reachable_deleteEdges_iff_exists_walk.mpr ⟨p, fun h => avoids (p.fst_mem_support_of_mem_edges h)⟩
          let U := sideTiles T rep tiles x y
          have aSide : a ∈ U := Finset.mem_filter.mpr ⟨sub ha, finish ▸ side⟩
          have subU : U ⊆ A := side_subset tree adj fam ha aSide
          rcases (A \ U).eq_empty_or_nonempty with empty | someRest
          · have equal : U = A := by
              simpa only [empty, Finset.empty_union] using Finset.sdiff_union_of_subset subU
            exact next simple finish (equal ▸ side_family (Or.inr rfl))
          · exact combine x fam U subU ⟨a, aSide⟩ someRest (side_family (Or.inl rfl))
      obtain ⟨p, path⟩ := (tree.connected x (rep a)).exists_isPath
      exact descend p path rfl atX
  obtain ⟨a, ha⟩ := nonempty
  exact solve tiles.card tiles rfl (fun _ h => h) ⟨a, ha⟩ (rep a)
    (fun R hR Q hQ _ _ _ => iff_of_true hR hQ)

end Lax610153Proofs
