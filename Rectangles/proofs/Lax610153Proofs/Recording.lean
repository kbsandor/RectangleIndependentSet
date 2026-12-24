import Lax610153Proofs.SpineLabels
import Lax610153Proofs.RecordInsert
import Lax610153Proofs.RodSwap
import Lax610153Proofs.SpineResults

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Combs Lax610153.Regions Lax610153.Extensions

variable {B : Box ℝ} {D : Set Rod} {E : Set Stroke} {e f : Tip} {w : Stroke}
open Lax610153.Rotate
variable {ι : Type} {S : ι → Segment} {q q' : State ι} {G : Choice} {d : ℕ} {g : Rules ι}

theorem record_initial {A : Finset ι} (h : Free S A B) :
    Recorded S B ⟨A, ∅⟩ ∅ := by
  refine ⟨initial_valid h, ⟨Set.finite_empty, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [drawing]

private theorem finite_heights (s : Segment) : (heights s).Finite := by
  unfold heights
  split
  · exact (Set.finite_singleton _).insert _
  · exact Set.finite_singleton _

theorem reserve_coordinates (hf : D.Finite) (G : Choice) :
    ∃ H : Choice, Fresh D H ∧ G.xs ⊆ H.xs ∧ G.ys ⊆ H.ys ∧ G.tol = H.tol := by
  classical
  have fy : (⋃ i ∈ D, heights i.bar).Finite := hf.biUnion fun _ _ => finite_heights _
  have fx : (⋃ i ∈ D, heights (turn i.bar)).Finite := hf.biUnion fun _ _ => finite_heights _
  refine ⟨⟨G.xs ∪ fx.toFinset,G.ys ∪ fy.toFinset,G.tol,G.pos⟩,?_,
    Finset.subset_union_left, Finset.subset_union_left, rfl⟩
  intro i hi
  constructor
  · intro a ha
    exact Finset.mem_union.mpr (Or.inr (fy.mem_toFinset.mpr (Set.mem_biUnion hi ha)))
  · intro a ha
    exact Finset.mem_union.mpr (Or.inr (fx.mem_toFinset.mpr (Set.mem_biUnion hi ha)))

private theorem relax_choice {H : Choice} {l r y : ℝ}
    (hx : G.xs ⊆ H.xs) (hy : G.ys ⊆ H.ys) (ht : G.tol = H.tol)
    (h : Admissible S q.free B q.combs H l r y) :
    Admissible S q.free B q.combs G l r y := by
  refine ⟨h.length_pos,h.inside,h.avoids,?_,?_,?_,h.transverse,?_,?_⟩
  · exact fun he => h.support (he.imp_left fun hw => hy hw)
  · exact fun he => h.left (he.imp_left fun hw => hx hw)
  · exact fun he => h.right (he.imp_left fun hw => hx hw)
  · rw [ht]
    exact h.nearLeft
  · rw [ht]
    exact h.nearRight

variable [DecidableEq ι]

/-- Retain the assignment of a proposed spine while reserving all
coordinates of earlier rods, including their endpoints. -/
theorem record_draw (h : Recorded S B q D) (hd : 0 < d) (move : Draw S B G d q q') :
    ∃ r F, Draw S B G d q r ∧ r.free = q'.free ∧ D ⊆ F ∧ Recorded S B r F ∧ Keeps D F := by
  obtain ⟨l,r,y,hs,count,rfl⟩ := move
  have hne := Finset.card_pos.mp (hd.trans_le count)
  have hc : Clear q.combs l r y := fun x hx =>
    Set.disjoint_left.mp hs.avoids (show (x,y) ∈ trace l r y from ⟨⟨hx.1.le,hx.2.le⟩,rfl⟩)
  obtain ⟨H,fresh,hx,hy,ht⟩ := reserve_coordinates h.diagram.finite G
  obtain ⟨a,b,c,_,_,_,_,ha,eq⟩ :=
    shorten_and_perturb h.valid.input h.valid.closed H hc hne H.pos
  obtain ⟨n,hn⟩ := (Set.infinite_univ (α := ℕ)).exists_notMem_finite
    (h.diagram.finite.image Rod.label)
  have hn' : ∀ i ∈ D, i.label ≠ n :=
    fun i hi e => hn.2 ⟨i,hi,e⟩
  refine ⟨insertComb S q a b c, _, ⟨a,b,c,relax_choice hx hy ht ha,by rwa [eq],rfl⟩,
    ?_,Set.subset_union_left,record_insert n hn' h fresh ha,spines_add ha.length_pos hn'⟩
  simp only [insertComb, eq]

theorem record_step (h : Recorded S B q D) (hd : 0 < d) (move : Step S B g d q q') :
    ∃ r F, Step S B g d q r ∧ r.free = q'.free ∧ D ⊆ F ∧ Recorded S B r F ∧ Keeps D F := by
  rcases move with hor | ver
  · obtain ⟨r,F,draw,free,sub,h',keep⟩ := record_draw h hd hor
    exact ⟨r,F,Or.inl draw,free,sub,h',keep⟩
  · obtain ⟨r,F,draw,free,sub,h',keep⟩ := record_draw (recorded_flip h) hd ver
    have twice := recorded_flip h'
    have eq : turn ∘ (turn ∘ S) = S := funext fun _ => turn_twice _
    rw [eq] at twice
    refine ⟨flipState r, flipRod '' F,Or.inr ?_,free,?_,twice,keeps_flip keep⟩
    · rw [flip_twice]
      exact draw
    · intro i hi
      exact ⟨flipRod i,sub (Set.mem_image_of_mem _ hi),flipRod_twice i⟩

/-- No extra feasibility assumption on generic choices is required,
even when restarting from a nonempty old drawing. -/
theorem record_threshold (g : Rules ι) (hd : 0 < d) {q : State ι} {D : Set Rod}
    (h : Recorded S B q D) :
    ∃ r F, Relation.ReflTransGen (Step S B g d) q r ∧ D ⊆ F ∧
      Recorded S B r F ∧ Stopped S B g d r ∧ Keeps D F := by
  by_cases stop : Stopped S B g d q
  · exact ⟨q,D,.refl,Set.Subset.refl _,h,stop,fun M hM => ⟨M,Set.Subset.refl _,hM⟩⟩
  unfold Stopped at stop
  push Not at stop
  obtain ⟨_,move⟩ := stop
  obtain ⟨r,F,step,_,sub,h',k⟩ := record_step h hd move
  obtain ⟨t,T,path,sub',out,done,k'⟩ := record_threshold g hd (q := r) (D := F) h'
  exact ⟨t,T,path.head step,sub.trans sub',out,done,keeps_trans k k'⟩
termination_by q.free.card
decreasing_by
  have := step_decreases step
  omega

end Lax610153Proofs
