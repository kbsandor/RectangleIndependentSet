import Lax610153Proofs.StripTile
import Lax610153Proofs.TerminalSides
import Lax610153Proofs.MarkEvents

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.Groups Lax610153.Strips Lax610153.StripSchedule Lax610153.WholeStrips
open Lax610153.Spines Lax610153.Combs Lax610153.Panels Lax610153.Predecessor Lax610153.Extensions
open Lax610153.SweepCharges
open Lax610153.Versions (Record base)
open scoped Classical

/-- The prefix in a group consists of the finished tiles and the open
part of the active tile already swept, with its boundary restored. -/
def stripGroupPrefix (W : Finset Region) (T P : Region) : Region :=
  (⋃ Z ∈ W, Z) ∪ closure (interior T ∩ interior P)

private theorem respects_group_prefix {e : Segment} {W : Finset Region} {T P : Region}
    (closedT : IsClosed T) (closedP : IsClosed P) (whole : ∀ Z ∈ W, respects e Z)
    (tile : respects e T) (part : respects e P) :
    respects e (stripGroupPrefix W T P) := by
  by_cases entered : ∃ Z ∈ W, points e ⊆ interior Z
  · obtain ⟨Z,hZ,inside⟩ := entered
    exact Or.inl (inside.trans (interior_mono
      (fun _ hp => Or.inl (Set.mem_iUnion₂.mpr ⟨Z,hZ,hp⟩))))
  have old : Disjoint (points e) (⋃ Z ∈ W, Z) := Set.disjoint_left.mpr fun p hp hit => by
    obtain ⟨Z,hZ,pZ⟩ := Set.mem_iUnion₂.mp hit
    have out := (whole Z hZ).resolve_left (fun h => entered ⟨Z,hZ,h⟩)
    exact Set.disjoint_left.mp out hp pZ
  have contained : closure (interior T ∩ interior P) ⊆ T ∩ P :=
    closure_minimal (Set.inter_subset_inter interior_subset interior_subset) (closedT.inter closedP)
  rcases tile with insideT | outsideT
  · rcases part with insideP | outsideP
    · have openClip : IsOpen (interior T ∩ interior P) := isOpen_interior.inter isOpen_interior
      refine Or.inl (fun p hp => interior_mono Set.subset_union_right ?_)
      exact openClip.subset_interior_closure ⟨insideT hp,insideP hp⟩
    · exact Or.inr (Set.disjoint_union_right.mpr
        ⟨old,outsideP.mono_right (contained.trans Set.inter_subset_right)⟩)
  · exact Or.inr (Set.disjoint_union_right.mpr
      ⟨old,outsideT.mono_right (contained.trans Set.inter_subset_left)⟩)

variable {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s} {X : Sheet m s}
variable {v : Fin m} {i : Index s}

/-- Pay only for the finished and active tile boundaries and the active
strip prefix. Free segments touching erased row boundaries incur this
charge only at a selected prefix. -/
theorem strip_group_prefix_free {ι : Type} {S : ι → Segment} {F : Finset ι} {d : ℕ}
    (hs : 0 < s) (h : presents r X) (price : limits S F A d) {W : Finset Region} {T : Region}
    (origin : ∀ Z ∈ insert T W,
      ∃ j ∈ members X v, ∃ x ∈ interior (zone A j), component (zone A j) x = Z)
    (active : i ∈ members X v) (t : ℝ) :
    ∃ J : Finset ι, J ⊆ F ∧
      J.card ≤ 168 * (d+2) * (insert T W).card * (base s)^m +
        168 * (d+2) * ((s+1) * (base s)^m) ∧
      ∀ a ∈ F, a ∉ J → respects (S a) (stripGroupPrefix W T (portion A i t)) := by
  classical
  let c := 168 * (d+2) * (base s)^m
  have data (Z : Region) (hz : Z ∈ insert T W) : IsClosed Z ∧
      ∃ J : Finset ι, J.card ≤ c ∧ ∀ a ∉ J, a ∈ F → respects (S a) Z := by
    obtain ⟨j,hj,x,_,rfl⟩ := origin Z hz
    have closed : IsClosed (component (zone A j) x) := isClosed_closure
    obtain ⟨J,_,count,safe⟩ := strip_tile_free (x := x) h hj price
    refine ⟨closed,J,count.trans (Nat.mul_le_mul_left _ (strip_intervals hs h hj).1),?_⟩
    intro a out ha
    apply segment_strict closed
    exact Set.disjoint_left.mpr fun p hp hit => out (safe a ha ⟨p,hp,hit⟩)
  obtain ⟨L,num,safe⟩ := collect_fixed (insert T W) c
    (fun Z a => a ∈ F → respects (S a) Z) (fun Z hZ => (data Z hZ).2)
  obtain ⟨M,nM,noM⟩ := free_sides r price (prefix_state h active t) ((strip_intervals hs h active).2 t)
  let J := (L ∪ M) ∩ F
  have closed := region_isClosed (sweep_complexity r (prefix_state h active t)
    ((strip_intervals hs h active).2 t)).1
  refine ⟨J,Finset.inter_subset_right,?_ ,?_⟩
  · apply (Finset.card_le_card Finset.inter_subset_left).trans
    apply (Finset.card_union_le L M).trans
    simpa only [c, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.add_le_add num nM
  intro a ha out
  have absent : a ∉ L ∪ M := fun hit => out (Finset.mem_inter.mpr ⟨hit,ha⟩)
  have rest (Z : Region) (hz : Z ∈ insert T W) : respects (S a) Z :=
    safe a (fun hit => absent (Finset.mem_union_left _ hit)) Z hz ha
  refine respects_group_prefix (data T (Finset.mem_insert_self _ _)).1 closed
    (fun Z hZ => rest Z (Finset.mem_insert_of_mem hZ)) (rest T (Finset.mem_insert_self _ _)) ?_
  exact noM a (fun hit => absent (Finset.mem_union_right _ hit)) ha

/-- The assigned-segment losses split into one set of row-end exceptions
for the whole version and another set for each active prefix. Finished
tiles contribute no further exceptions. -/
theorem strip_group_prefix_assigned (hs : 0 < s) (h : presents r X) (v : Fin m)
    (V : Finset Region) (origin : ∀ T, T ∈ V ↔
      ∃ i ∈ members X v, ∃ x ∈ interior (zone A i), component (zone A i) x = T)
    (apart : (V : Set Region).PairwiseDisjoint interior) :
    ∃ J : Finset Rod, J.card ≤ 2 * Q r X ∧
      ∀ W : Finset Region, W ⊆ V → ∀ i ∈ members X v, ∀ x ∈ interior (zone A i), ∀ t : ℝ,
        ∃ L : Finset Rod, L.card ≤ 2 * ((s+1) * (base s)^m) ∧
          ∀ j ∉ J, j ∉ L → protectedAt r X v j →
            respects j.bar (stripGroupPrefix W (component (zone A i) x) (portion A i t)) := by
  obtain ⟨J, count, global⟩ := strip_tile_assigned hs h v
  refine ⟨J,count,?_⟩
  intro W whole i hi x hx t
  obtain ⟨L, localCount, localSafe⟩ := terminal_assigned hs h hi t
  have closedPart : IsClosed (portion A i t) :=
    region_isClosed (sweep_complexity r (prefix_state h hi t) ((strip_intervals hs h hi).2 t)).1
  have regular (Z : Region) (hZ : Z ∈ V) : closure (interior Z) = Z := by
    obtain ⟨k,hk,y,_,rfl⟩ := (origin Z).mp hZ
    exact region_closure_interior
      (component_region (sweep_complexity r (whole_state h hk) (whole_intervals h hk)).1 y)
  refine ⟨L,localCount,?_⟩
  intro j awayJ awayL hj
  obtain ⟨k,hk,y,hy,inside⟩ := global j awayJ hj
  have home : component (zone A k) y ∈ V := (origin _).mpr ⟨k,hk,y,hy,rfl⟩
  have safe (Z : Region) (hZ : Z ∈ V) : respects j.bar Z := by
    by_cases own : component (zone A k) y = Z
    · exact Or.inl (own ▸ inside)
    · have dis := (apart home hZ own).closure_right isOpen_interior
      rw [regular _ hZ] at dis
      exact Or.inr (dis.mono_left inside)
  exact respects_group_prefix isClosed_closure closedPart
    (fun Z hZ => safe Z (whole hZ))
    (safe _ ((origin _).mpr ⟨i,hi,x,hx,rfl⟩)) (localSafe j awayL hj)

/-- A generic point inside a tile is on its restricted sweep frontier
at the original strip event. Earlier whole tiles do not change that
event, including when their boundaries meet the active tile. -/
theorem strip_group_prefix_event {V W : Finset Region} {T P : Region} {p : Point}
    (previous : W ⊆ V) (tile : T ∈ V) (fresh : T ∉ W)
    (reg : ∀ Z ∈ V, IsRegion Z) (apart : (V : Set Region).PairwiseDisjoint interior)
    (hP : IsRegion P) (inside : p ∈ interior T) (event : p ∈ frontier P) :
    p ∈ frontier (stripGroupPrefix W T P) := by
  have hPclosed := region_isClosed hP
  have pP : p ∈ closure (interior P) := by
    rw [region_closure_interior hP, ← hPclosed.closure_eq]
    exact event.1
  have enters : p ∈ closure (interior T ∩ interior P) :=
    isOpen_interior.inter_closure ⟨inside,pP⟩
  refine ⟨subset_closure (Or.inr enters),fun pin => ?_⟩
  have disjointOld (Z : Region) (hZ : Z ∈ W) : Disjoint (interior T) Z := by
    have neq : T ≠ Z := fun eq => fresh (eq.symm ▸ hZ)
    have dis := (apart tile (previous hZ) neq).closure_right isOpen_interior
    rw [region_closure_interior (reg Z (previous hZ))] at dis
    exact dis
  have localSub : interior T ∩ interior (stripGroupPrefix W T P) ⊆ P := by
    rintro q ⟨qT,qPrefix⟩
    rcases (show q ∈ stripGroupPrefix W T P from interior_subset qPrefix) with past | active
    · obtain ⟨Z,hZ,qZ⟩ := Set.mem_iUnion₂.mp past
      exact (Set.disjoint_left.mp (disjointOld Z hZ) qT qZ).elim
    · exact closure_minimal
        (Set.inter_subset_right.trans interior_subset : interior T ∩ interior P ⊆ P)
        hPclosed active
  exact event.2 (interior_maximal localSub (isOpen_interior.inter isOpen_interior) ⟨inside,pin⟩)

/-- The actual strip sweep supplies the event in the unique tile
containing any generic interior point of the frame. -/
theorem strip_group_mark_events (hs : 0 < s) (h : presents r X) (v : Fin m)
    (V : Finset Region) (origin : ∀ T, T ∈ V ↔
      ∃ i ∈ members X v, ∃ x ∈ interior (zone A i), component (zone A i) x = T)
    (reg : ∀ T ∈ V, IsRegion T) (apart : (V : Set Region).PairwiseDisjoint interior) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ p ∈ interior (boxSet B), p.1 ∉ Z → p.2 ∉ Z →
      ∃ i ∈ members X v, ∃ T ∈ V, p ∈ interior T ∧
        ∃ t : ℝ, ∀ W : Finset Region, W ⊆ V → T ∉ W →
          p ∈ frontier (stripGroupPrefix W T (portion A i t)) := by
  obtain ⟨Z,count,events⟩ := mark_events hs h v
  refine ⟨Z,count,?_⟩
  intro p hp hx hy
  obtain ⟨i,hi,inside,t,atEvent⟩ := events p hp hx hy
  let T := component (zone A i) p
  have member : T ∈ V := (origin T).mpr ⟨i,hi,p,inside,rfl⟩
  have closed : IsClosed (zone A i) :=
    region_isClosed (sweep_complexity r (whole_state h hi) (whole_intervals h hi)).1
  have inTile : p ∈ interior T := by
    unfold T
    rw [component_open_part closed]
    exact mem_connectedComponentIn inside
  have hP : IsRegion (portion A i t) :=
    (sweep_complexity r (prefix_state h hi t) ((strip_intervals hs h hi).2 t)).1
  exact ⟨i,hi,T,member,inTile,t,fun W hW fresh =>
    strip_group_prefix_event hW member fresh reg apart hP inTile atEvent⟩

end Lax610153Proofs
