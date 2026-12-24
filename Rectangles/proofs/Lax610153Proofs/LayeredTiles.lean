import Lax610153Proofs.TileBags
import Lax610153Proofs.RimGraph
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! A breadth-first choice of parents in the cell construction of §2.3
gives a single decomposition in which each bag meets each distance
layer at most three times. The layering concerns tiles. -/
namespace Lax610153Proofs
open SimpleGraph Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.CellGrid Lax610153.TriangleGrid Lax610153.GridCotree
open Lax610153.LinkGraph Lax610153.PlanarBags
open scoped Classical

private noncomputable def breadthLabels {α : Type} [DecidableEq α] (root : α)
    (parent : α → α) (level : α → ℕ)
    (decrease : ∀ x, x ≠ root → level (parent x) < level x) (x : α) : Finset α :=
  if _h : x = root then {root}
  else insert x (breadthLabels root parent level decrease (parent x))
termination_by level x
decreasing_by exact decrease x _h


private theorem breadth_labels {α : Type} (D : SimpleGraph α) (root : α)
    (conn : D.Connected) :
    ∃ (parent : α → α) (level : α → ℕ) (labels : α → Finset α),
      (∀ x, x ≠ root → D.Adj (parent x) x ∧ level (parent x) < level x ∧
        labels (parent x) ⊆ labels x) ∧
      (∀ x, x ∈ labels x ∧ Set.InjOn level ↑(labels x)) ∧
      (∀ x z, z ∈ labels x → z ≠ x → x ≠ root ∧ z ∈ labels (parent x)) ∧
      (∀ x y, D.Adj x y → level x ≤ level y + 1) := by
  classical
  let level (x : α) := D.dist x root
  have closer (x : α) (ne : x ≠ root) :
      ∃ y, D.Adj y x ∧ level y < level x := by
    obtain ⟨p, shortest⟩ := conn.exists_walk_length_eq_dist x root
    cases p with
    | nil => exact (ne rfl).elim
    | cons edge tail =>
      refine ⟨_, edge.symm, (D.dist_le tail).trans_lt ?_⟩
      change tail.length < D.dist x root
      rw [← shortest, Walk.length_cons]
      exact Nat.lt_succ_self _
  let parent (x : α) :=
    if h : x = root then root else Classical.choose (closer x h)
  have selects (x : α) (h : x ≠ root) :
      D.Adj (parent x) x ∧ level (parent x) < level x := by
    simpa only [parent, dif_neg h] using Classical.choose_spec (closer x h)
  let labels := breadthLabels root parent level (fun x h => (selects x h).2)
  have labelStep (x : α) (h : x ≠ root) : labels x = insert x (labels (parent x)) := by
    unfold labels
    rw [breadthLabels, dif_neg h]
  have labelRoot : labels root = {root} := by
    unfold labels
    rw [breadthLabels, dif_pos rfl]

  have path (x : α) : (∀ y ∈ labels x, level y ≤ level x) ∧
      Set.InjOn level ↑(labels x) := by
    induction x using (measure level).wf.induction with
    | h x ih =>
      by_cases eq : x = root
      · subst x
        rw [labelRoot]
        exact ⟨by simp,by simp⟩
      obtain ⟨_,lt⟩ := selects x eq
      obtain ⟨le,inj⟩ := ih (parent x) lt
      rw [labelStep x eq]
      refine ⟨?_,?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hh
        · exact le_rfl
        · exact (le y hh).trans lt.le
      · intro u hu v hv same
        rcases Finset.mem_insert.mp hu with equ | hu <;>
          rcases Finset.mem_insert.mp hv with eqv | hv
        · exact equ.trans eqv.symm
        · subst u
          exact (((le _ hv).trans_lt lt).ne same.symm).elim
        · subst v
          exact (((le _ hu).trans_lt lt).ne same).elim
        · exact inj hu hv same
  refine ⟨parent, level, labels, ?_, ?_, ?_, ?_⟩
  · intro x h
    exact ⟨(selects x h).1, (selects x h).2,
      (labelStep x h).symm ▸ Finset.subset_insert _ _⟩
  · intro x
    have mem : x ∈ labels x := by
      by_cases h : x = root
      · subst x
        rw [labelRoot]
        exact Finset.mem_singleton_self _
      · rw [labelStep x h]
        exact Finset.mem_insert_self _ _
    exact ⟨mem,(path x).2⟩
  · intro x z member ne
    have notRoot : x ≠ root := by
      rintro rfl
      exact ne (Finset.mem_singleton.mp (labelRoot ▸ member))
    rw [labelStep x notRoot] at member
    exact ⟨notRoot, (Finset.mem_insert.mp member).resolve_left ne⟩

  · intro x y adj
    exact (conn.dist_triangle (u := x) (v := y) (w := root)).trans
      (by rw [dist_eq_one_iff_adj.mpr adj,Nat.add_comm])

private theorem labelled_bag_bound {α : Type} (tag : Site → α) (labels : α → Finset α)
    (level : α → ℕ) (inj : ∀ x, Set.InjOn level ↑(labels x))
    (a b : ℤ) (t : Triangle) (I : Finset ℕ) :
    ((bag a b tag labels t).filter (fun x => level x ∈ I)).card ≤ 3 * I.card := by
  let L := fun p => (labels (tag (anchor a b p))).filter (fun x => level x ∈ I)
  have cover : (bag a b tag labels t).filter (fun x => level x ∈ I) ⊆
      (vertices t).biUnion L := by
    intro x hx
    obtain ⟨mem,lay⟩ := Finset.mem_filter.mp hx
    obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp mem
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hx,lay⟩⟩
  have cost (p : Site) : (L p).card ≤ I.card :=
    Finset.card_le_card_of_injOn level (fun x hx => (Finset.mem_filter.mp hx).2)
      ((inj _).mono (fun _ hx => (Finset.mem_filter.mp hx).1))
  have small : (vertices t).card ≤ 3 := by
    unfold vertices
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ ∑ p ∈ vertices t, (L p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ vertices t, I.card := Finset.sum_le_sum fun p _ => cost p
    _ ≤ _ := by simpa only [Finset.sum_const,smul_eq_mul] using Nat.mul_le_mul_right I.card small

variable {a b : ℤ}

/-- A single decomposition suffices for every induced subgraph. -/
theorem layered_grid_bags {α : Type} [Finite α] (G : SimpleGraph α)
    (ha : 0 < a) (hb : 0 < b) (tag : Site → α)
    (blocks : ∀ x, ((board a b).filter (fun p => tag p = x)).Nonempty ∧
      linked ((board a b).filter (fun p => tag p = x)))
    (adj : ∀ x y, G.Adj x y → ∃ p ∈ board a b, ∃ q ∈ board a b,
      tag p = x ∧ tag q = y ∧ neighbor p q)
    (root : α) (conn : G.Connected) :
    ∃ (N : Type) (T : SimpleGraph N) (B : N → Finset α) (level : α → ℕ),
      Finite N ∧ RimTreeDecomposition G T B ∧ (∀ x, ∃ t, x ∈ B t) ∧
      (∀ x y, G.Adj x y → level x ≤ level y + 1) ∧
      ∀ t (I : Finset ℕ), ((B t).filter (fun x => level x ∈ I)).card ≤ 3 * I.card := by
  obtain ⟨parent,level,labels,older,self,only,jump⟩ := breadth_labels G root conn
  obtain ⟨r,prev,ht,mem,rt,step⟩ := cell_parents (board a b) tag root parent level
    (fun x ne => (older x ne).2.1) blocks (fun x ne => adj _ _ ((older x ne).1.symm))
  let R : CellTree a b := ⟨r,prev,ht,mem,fun p hp ne => by
    obtain ⟨x,y,z,_⟩ := step p hp ne
    exact ⟨x,y,z⟩⟩
  let T := linkGraph (faces a b) (retained R) firstFace secondFace
  let B := fun t : ↥(faces a b) => bag a b tag labels t.val
  have contains {p : Site} (hp : p ∈ board a b) {t : Triangle} (pt : p ∈ vertices t) :
      tag p ∈ bag a b tag labels t := by
    apply Finset.mem_biUnion.mpr
    exact ⟨_,pt,by simpa [anchor,hp] using (self (tag p)).1⟩
  refine ⟨_,T,B,level,inferInstance,⟨cotree_is_tree ha hb R,?_,?_⟩,?_,jump,fun t =>
    labelled_bag_bound tag labels level (fun x => (self x).2) a b t.val⟩
  · intro z
    let S := fun p => z ∈ labels (tag p)
    have up (p : Site) (hp : p ∈ board a b) (sp : S p) (diff : tag p ≠ z) :
        p ≠ R.root ∧ S (R.prev p) := by
      obtain ⟨ne,above⟩ := only (tag p) z sp (Ne.symm diff)
      have neq : p ≠ r := by rintro rfl; exact ne rt
      refine ⟨neq,?_⟩
      change z ∈ labels (tag (prev p))
      rcases (step p hp neq).2.2.2 with same | ⟨_,eq⟩
      · rw [same]; exact sp
      · rw [eq]; exact above
    have down (p : Site) (hp : p ∈ board a b) (ne : p ≠ R.root) (sp : S (R.prev p)) :
        S p := by
      change z ∈ labels (tag (prev p)) at sp
      rcases (step p hp ne).2.2.2 with same | ⟨nz,eq⟩
      · rw [same] at sp; exact sp
      · rw [eq] at sp; exact (older _ nz).2.2 sp
    have full (p : Site) (_ : p ∈ board a b) (same : tag p = z) : S p := by
      unfold S; rw [same]; exact (self z).1
    have occ : {t | z ∈ B t} = {t : ↥(faces a b) | sees a b S t.val} := by
      ext t
      simp [sees,S,B,bag]
    rw [occ]
    exact link_connected _ _ _ _ (retained_valid R) _ (cotree_cut ha hb R tag z S
      (blocks z).2 full up down)
  · intro x y xy
    obtain ⟨p,hp,q,hq,rfl,rfl,hn⟩ := adj x y xy
    obtain ⟨t,ht,pt,qt⟩ := neighbors_share_face hp hq hn
    exact ⟨⟨t,ht⟩,contains hp pt,contains hq qt⟩
  · intro x
    obtain ⟨p,mem⟩ := (blocks x).1
    obtain ⟨hp,rfl⟩ := Finset.mem_filter.mp mem
    exact ⟨⟨_,(cell_face hp).1⟩,contains hp (cell_face hp).2⟩


theorem layered_tile_bags {B : Box ℝ} (V : Finset Region) (size : proper B)
    (cover : (⋃ T ∈ V, T) = boxSet B) (apart : (V : Set Region).PairwiseDisjoint interior)
    (reg : ∀ T ∈ V, IsRegion T ∧ IsConnected (interior T)) :
    ∃ (N : Type) (T : SimpleGraph N) (bag : N → Finset ↥V) (level : ↥V → ℕ),
      Finite N ∧ RimTreeDecomposition (tileGraph V) T bag ∧ (∀ x, ∃ t, x ∈ bag t) ∧
      (∀ x y, (tileGraph V).Adj x y → level x ≤ level y + 1) ∧
      ∀ t (I : Finset ℕ), ((bag t).filter (fun x => level x ∈ I)).card ≤ 3 * I.card := by
  have conn := tile_graph_connected V size (fun t h => (reg t h).1)
    (fun t h => (reg t h).2.nonempty) cover apart
  obtain ⟨root⟩ := conn.nonempty
  obtain ⟨a,b,tag,ha,hb,blocks,adj⟩ := tile_labelling V root size cover apart reg
  refine layered_grid_bags (tileGraph V) ha hb tag ?_ adj root conn
  intro x
  convert blocks x using 2 <;> ext <;> simp

end Lax610153Proofs
