import Lax610153Proofs.RecursiveEntry
import Lax610153Proofs.LaterLocation
import Lax610153Proofs.TerminalIsolation

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.StripSchedule Lax610153.WholeStrips Lax610153.SweepCharges
open Lax610153.Spines Lax610153.Slabs Lax610153.Levels Lax610153.Overlay
open Lax610153.Groups Lax610153.Predecessor
open Lax610153.Versions (base Record)
variable {ι : Type} {B : Cell} {S : ι → Segment} {m s d G : ℕ}
variable {k l : Level S B m s} {H : Memory} {D : Stage ι s}
variable {X Y : Sheet m s} {F : Finset Segment} {v : Fin m} {i j : Index s}
variable {P T : Region}

open Lax610153.Rim Lax610153.SegmentTrees Lax610153.Extensions
variable {rest : List (Stage ι s)} {tail : List (Level S B m s × Sheet m s)} {ds : List ℕ}
variable {V : Finset ι} {R : Region} {L w : ℕ}

variable {visits : List (Level S B m s × Sheet m s)} {e : Segment}

def slabWidth (m s : ℕ) := 192*((s+1)*(base s)^m)^2

def rimSize (m s G : ℕ) :=
  entrySides m s G + 2*(entrySides m s G + slabWidth m s)^2

def isolationWidth (m s G L w : ℕ) :=
  max w (max ((slabWidth m s + 2) * rimSize m s G)
    (terminalWidth (entrySides m s G) ((s+1)*(base s)^m) L))

theorem widen_tree {u : ℕ} {U : Set Region} (tree : RegionTree u P U) (le : u ≤ w) :
    RegionTree w P U := by
  induction tree with
  | leaf P reg budget => exact .leaf _ reg (budget.trans le)
  | split P C V reg ne cover apart budget _ ih =>
    exact .split _ _ _ reg ne cover apart (budget.trans le) ih

theorem widen_isolation {u : ℕ} (t : isolates S V P u) (le : u ≤ w) : isolates S V P w := by
  obtain ⟨U,f,tree,inj,inside⟩ := t
  exact ⟨U,f,widen_tree tree le,inj,inside⟩

theorem free_subset {U : Finset ι} (input : Free S V B) (sub : U ⊆ V) : Free S U B :=
  ⟨fun i hi => input.inside i (sub hi),fun _ hi _ hj ne => input.separate (sub hi) (sub hj) ne,
    fun _ hi _ hj ne => input.distinctY (sub hi) (sub hj) ne,fun _ hi _ hj ne => input.distinctX (sub hi) (sub hj) ne⟩

theorem terminal_width_le {u p : ℕ} (hp : p ≤ u) (hd : d ≤ L) (n : ℕ) :
    terminalWidth p n d ≤ terminalWidth u n L := by
  unfold terminalWidth
  gcongr

/-- Strict containment at every earlier slab and at the terminal strip,
including the information needed for correcting the terminal order. -/
def followsSlabs (S : ι → Segment) (v : Fin m)
    (visits : List (Level S B m s × Sheet m s)) (stages : List (Stage ι s)) (e : Segment) :=
  (∀ pre w post, stages = pre ++ w :: post →
    ∃ i ∈ w.strips, ∃ P ∈ w.slabs i, points e ⊆ interior (laterImage post P)) ∧
  (∀ l Y, visits.getLast? = some (l,Y) →
    (∃ i ∈ members Y v, points e ⊆ interior (zone l.A i)) ∧
    ((∃ b ∈ l.q.free, S b = e) ∨ (∃ j, protectedAt l.book Y v j ∧ j.bar = e)))

theorem follows_tail (safe : followsSlabs S v ((k,X)::(l,Y)::tail) (D::rest) e) :
    followsSlabs S v ((l,Y)::tail) rest e := by
  exact ⟨fun pre w post eq => safe.1 (D::pre) w post (by simp [eq]),
    fun k X eq => safe.2 k X (by simpa using eq)⟩

theorem stage_slab_sub (here : AtScale F v G d H k l X Y D)
    (hi : i ∈ members X v) (ht : T ∈ D.slabs i) : T ⊆ zone k.A i := by
  obtain ⟨M,_,_,div⟩ := here.chosen
  rw [← div.cover i hi]
  exact fun _ hp => Set.mem_iUnion₂.mpr ⟨T,ht,hp⟩

theorem follows_slab (here : AtScale F v G d H k l X Y D)
    (safe : followsSlabs S v ((k,X)::(l,Y)::tail) (D::rest) e) :
    ∃ j ∈ members X v, ∃ T ∈ D.slabs j, points e ⊆ interior (laterImage rest T) := by
  obtain ⟨j,hj,ht⟩ := safe.1 [] D rest rfl
  exact ⟨j,by rw [← here.index]; exact hj,ht⟩

theorem follows_strip (parts : Partitions F v G H ((k,X)::tail) ds rest)
    (safe : followsSlabs S v ((k,X)::tail) rest e) :
    ∃ j ∈ members X v, points e ⊆ interior (laterImage rest.tail (zone k.A j)) := by
  cases parts with
  | last => exact (safe.2 k X rfl).1
  | @more _ _ _ _ _ _ _ _ _ stages here _ =>
    obtain ⟨j,hj,T,ht,inside⟩ := follows_slab here safe
    exact ⟨j,hj,inside.trans (interior_mono (later_mono stages (stage_slab_sub here hj ht)))⟩

theorem follows_piece (h : presents k.book X) (here : AtScale F v G d H k l X Y D)
    (hi : i ∈ members X v) (sub : R ⊆ zone k.A i) (reg : IsRegion R)
    (safe : followsSlabs S v ((k,X)::(l,Y)::tail) (D::rest) e)
    (inside : points e ⊆ interior (laterImage rest R)) :
    ∃ T ∈ D.slabs i, points e ⊆ interior (laterImage rest (closure (interior (R ∩ T)))) := by
  obtain ⟨j,hj,T,ht,within⟩ := follows_slab here safe
  have same := later_strip_index rest h hi hj e (inside.trans (interior_mono (later_mono rest sub)))
    (within.trans (interior_mono (later_mono rest (stage_slab_sub here hj ht))))
  subst j
  obtain ⟨M,_,_,div⟩ := here.chosen
  refine ⟨T,ht,?_⟩
  rw [later_clip,clip_interior (later_region rest reg) (later_region rest (div.geometry i hi T ht).1)]
  exact Set.subset_inter inside within

end Lax610153Proofs
