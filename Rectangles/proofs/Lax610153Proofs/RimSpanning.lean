import Lax610153Proofs.RimDiameter
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card

namespace Lax610153Proofs
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The closed-neighborhood rim bound applies when each vertex outside
the two designated sets has a neighbor among the added tiles. The
exceptional set may overlap the added set. -/
theorem rim_pair_distance (connected : G.Connected) (A E : Finset V)
    (cover : ∀ v, v ∉ A → v ∉ E → ∃ a ∈ A, G.Adj v a) :
    ∀ u v, G.dist u v ≤ 3*A.card + E.card := by
  classical
  have nearby (v : V) (hv : v ∉ E) : ∃ a ∈ A, v ∈ G.ball a 2 := by
    by_cases added : v ∈ A
    · exact ⟨v,added, by rw [G.ball_two]; exact Set.mem_insert _ _⟩
    · obtain ⟨a,ha,adj⟩ := cover v added hv
      refine ⟨a,ha,?_⟩
      rw [G.ball_two]
      exact Set.mem_insert_of_mem _ adj.symm
  intro u v
  obtain ⟨p,shortest⟩ := connected.exists_walk_length_eq_dist u v
  have count := rim_shortest_walk_vertices_le p shortest A E nearby
  omega

private theorem shortest_predecessor (connected : G.Connected)
    {root x : V} (different : x ≠ root) :
    ∃ y, G.Adj x y ∧ G.dist root y + 1 = G.dist root x := by
  obtain ⟨p,shortest⟩ := connected.exists_walk_length_eq_dist x root
  cases p with
  | nil => exact (different rfl).elim
  | @cons _ y _ adj tail =>
    have tailShortest := G.length_eq_dist_of_subwalk shortest (tail.isSubwalk_cons adj)
    refine ⟨y,adj,?_⟩
    rw [dist_comm (u := root) (v := x), dist_comm (u := root) (v := y), ← shortest, ← tailShortest]
    rfl

/-- A finite connected graph has a spanning tree preserving all
distances measured from the designated root. -/
theorem rooted_shortest_tree [Finite V] (connected : G.Connected) (root : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ x, T.dist root x = G.dist root x := by
  classical
  choose! parent adj step using fun x hx =>
    shortest_predecessor (root := root) (x := x) connected hx
  let T : SimpleGraph V :=
    { Adj := fun x y => (x ≠ root ∧ parent x = y) ∨ (y ≠ root ∧ parent y = x)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by
        change (x ≠ root ∧ parent x = x) ∨ (x ≠ root ∧ parent x = x) at h
        obtain ⟨ne,eq⟩ := h.elim id id
        exact (adj x ne).ne eq.symm⟩ }
  have sub : T ≤ G := by
    intro x y h
    rcases h with ⟨ne,e⟩ | ⟨ne,e⟩
    · exact e ▸ adj x ne
    · exact e ▸ (adj y ne).symm
  have toRoot (x : V) : ∃ p : T.Walk x root, p.length = G.dist root x := by
    refine (measure (fun a : V => G.dist root a)).wf.induction
      (C := fun a : V => ∃ p : T.Walk a root, p.length = G.dist root a) x ?_
    intro a ih
    by_cases atRoot : a = root
    · subst a
      exact ⟨.nil, by simp⟩
    have dec : G.dist root (parent a) < G.dist root a := by
      rw [← step a atRoot]
      exact Nat.lt_succ_self _
    obtain ⟨p,hp⟩ := ih (parent a) dec
    refine ⟨p.cons (Or.inl ⟨atRoot,rfl⟩),?_⟩
    rw [Walk.length_cons,hp,step a atRoot]
  have tConnected : T.Connected := (T.connected_iff_exists_forall_reachable).mpr
    ⟨root, fun x => by obtain ⟨p,_⟩ := toRoot x; exact ⟨p.reverse⟩⟩
  let W := {x : V // x ≠ root}
  let toEdge (x : W) : T.edgeSet :=
    ⟨s(x.val,parent x.val), show T.Adj x.val (parent x.val) from Or.inl ⟨x.property,rfl⟩⟩
  have bij : Function.Bijective toEdge := by
    constructor
    · intro x y eq
      have h : s(x.val,parent x.val) = s(y.val,parent y.val) := congrArg Subtype.val eq
      rcases (Sym2.mk_eq_mk_iff (p := (x.val,parent x.val)) (q := (y.val,parent y.val))).mp h with same | rev
      · exact Subtype.ext (congrArg Prod.fst same)
      · have one : x.val = parent y.val := congrArg Prod.fst rev
        have two : parent x.val = y.val := congrArg Prod.snd rev
        have dx := step x.val x.property
        have dy := step y.val y.property
        rw [two] at dx
        rw [← one] at dy
        omega
    · rintro ⟨e,he⟩
      induction e using Sym2.inductionOn with
      | hf x y =>
        rcases (show T.Adj x y from he) with ⟨ne,eq⟩ | ⟨ne,eq⟩
        · refine ⟨⟨x,ne⟩,Subtype.ext ?_⟩
          change s(x,parent x) = s(x,y)
          rw [eq]
        · refine ⟨⟨y,ne⟩,Subtype.ext ?_⟩
          change s(y,parent y) = s(x,y)
          rw [eq, Sym2.eq_swap]
  have card : Nat.card T.edgeSet + 1 = Nat.card V := by
    rw [← Nat.card_congr (Equiv.ofBijective toEdge bij)]
    have count := Set.ncard_sdiff_singleton_add_one (a := root) (s := Set.univ) (Set.mem_univ root)
    have typeEq : (Set.univ \ ({root} : Set V) : Set V) = {x | x ≠ root} := by ext; simp
    rw [typeEq,Set.ncard_univ,← Nat.card_coe_set_eq] at count
    exact count
  have tree := isTree_iff_connected_and_card.mpr ⟨tConnected,card⟩
  refine ⟨T,sub,tree,?_⟩
  intro x
  obtain ⟨p,hp⟩ := toRoot x
  obtain ⟨q,hq⟩ := tConnected.exists_walk_length_eq_dist root x
  refine le_antisymm ?_ ?_
  · simpa [hp] using dist_le p.reverse
  · simpa [hq] using dist_le (q.mapLe sub)

/-- With the rim-neighborhood hypothesis, a rooted spanning tree has
depth at most three times the number of added tiles plus the number
of exceptional vertices. -/
theorem rim_rooted_tree [Finite V] (connected : G.Connected) (A E : Finset V)
    (cover : ∀ v, v ∉ A → v ∉ E → ∃ a ∈ A, G.Adj v a) (root : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ x,
      ∃ p : T.Walk root x, p.IsPath ∧ p.length ≤ 3*A.card + E.card := by
  obtain ⟨T,sub,tree,depth⟩ := rooted_shortest_tree connected root
  refine ⟨T,sub,tree,fun x => ?_⟩
  obtain ⟨p,shortest⟩ := tree.connected.exists_walk_length_eq_dist root x
  exact ⟨p,p.isPath_of_length_eq_dist shortest,
    (shortest.trans (depth x)).le.trans (rim_pair_distance connected A E cover root x)⟩

end Lax610153Proofs
