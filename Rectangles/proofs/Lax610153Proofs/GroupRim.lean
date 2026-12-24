import Lax610153Proofs.GroupRimClips
import Lax610153Proofs.TileBags
import Lax610153Proofs.RimReduction

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.CellGrid Lax610153.SegmentTrees Lax610153.Rim
open Lax610153.GroupSweep
open scoped Classical

theorem group_clip_origin {P Q : Region} (regP : IsRegion P) (regQ : IsRegion Q)
    {x p : Point} (h : reflexAt (component (closure (interior (P ∩ Q))) x) p) :
    reflexAt P p ∨ reflexAt Q p := by
  let R (i : Bool) : Region := if i then P else Q
  have eq : (⋂ i ∈ (Finset.univ : Finset Bool), R i) = P ∩ Q := by
    ext z
    simp only [Set.mem_iInter, Finset.mem_univ, true_implies, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨h true,h false⟩
    · intro h i
      cases i
      · exact h.2
      · exact h.1
  have shape (i : Bool) (_ : i ∈ Finset.univ) : IsRegion (R i) := by cases i <;> assumption
  obtain ⟨i,_,origin⟩ := (component_reflex_origin Finset.univ R shape (eq.symm ▸ h)).2
  cases i
  · exact Or.inr origin
  · exact Or.inl origin

private theorem reflex_ncard_le_sides {P : Region} (reg : IsRegion P) :
    {p | reflexAt P p}.ncard ≤ sides P := by
  let f (p : Point) := (p,false)
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  calc
    {p | reflexAt P p}.ncard = (f '' {p | reflexAt P p}).ncard :=
      (inj.injOn.ncard_image).symm
    _ ≤ sides P := Set.ncard_le_ncard
      (by rintro _ ⟨p,hp,rfl⟩; exact reflexAt_corner hp) (corners_finite reg)

theorem group_clip_complexity {P Q : Region} {x : Point} (regP : IsRegion P) (regQ : IsRegion Q) :
    sides (component (closure (interior (P ∩ Q))) x) ≤
      2 * ({p | reflexAt P p}.ncard + sides Q) + 4 := by
  have sub : {p | reflexAt (component (closure (interior (P ∩ Q))) x) p} ⊆
      {p | reflexAt P p} ∪ {p | reflexAt Q p} :=
    fun _ hp => group_clip_origin regP regQ hp
  have finite := (finite_reflex regP).union (finite_reflex regQ)
  have bound := (Set.ncard_le_ncard sub finite).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left (reflex_ncard_le_sides regQ) _))
  exact (component_turn_bound (clip_region regP regQ) x).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 bound) 4)

private theorem group_rim_width {G : ℕ} (hG : 1 ≤ G) :
    rimWidth (512*G^2) G ≤ 10^100*G^8 := by
  let u := 512*G^2
  have sq : G ≤ G^2 := Nat.le_self_pow (by decide) G
  have sq0 : 1 ≤ G^2 := pow_pos (show 0 < G from hG) _
  have fourth : G^2 ≤ G^4 := Nat.pow_le_pow_right hG (by decide)
  have n : 3*(u+8)+G+1 ≤ 1600*G^2 := by dsimp only [u]; omega
  have m : u+3*(3*(u+8)+G+1)*u ≤ 3000000*G^4 := by
    have product : 3*(3*(u+8)+G+1)*u ≤ 2457600*G^4 := calc
      _ ≤ 3*(1600*G^2)*u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 n)
      _ = _ := by dsimp only [u]; ring
    dsimp only [u] at product ⊢
    omega
  change 6*(u+3*(3*(u+8)+G+1)*u)^2 ≤ _
  calc
    _ ≤ 6*(3000000*G^4)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left m 2)
    _ = (6*3000000^2)*G^8 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

private theorem empty_quadrant (p : Point) (r u : Bool) : ¬ quadrant ∅ p r u := by
  rintro ⟨e,he,all⟩
  have half : e/2 ∈ Set.Ioo 0 e := ⟨by linarith,by linarith⟩
  exact all (e/2) half (e/2) half

private theorem empty_region_sides : sides (∅ : Region) = 0 := by
  have no : corners (∅ : Region) = ∅ := by
    ext p
    simp [corners,empty_quadrant]
  simp [sides,no]

/-- The rim split on the actual groups keeps every segment already inside
the slab, with small leaves whose reflex corners come from the clip inputs. -/
theorem group_rim {ι : Type} {B : Box ℝ} {S : ι → Segment} {V : Finset ι}
    {G k d : ℕ} {F : Finset Region} {P : Region} {M : Finset Point}
    (pack : Packed B S V k d F) (nonempty : F.Nonempty) (hk : 1 ≤ k) (room : 8*k^2 ≤ G)
    (reg : IsRegion P) (sub : P ⊆ boxSet B) (cost : sides P ≤ 512*G^2)
    (few : {p | reflexAt P p}.ncard ≤ 2*G)
    (marks : ∀ Q ∈ F, ∃ x ∈ M, x ∈ interior Q) (limit : (M.filter (· ∈ interior P)).card ≤ G) :
    ∃ U : Set Region, RegionTree (10^100*G^8) P U ∧
      (∀ i ∈ V, points (S i) ⊆ interior P → ∃ R ∈ U, points (S i) ⊆ interior R) ∧
      ∀ R ∈ U, IsRegion R ∧ sides R ≤ 10*G ∧
        ∃ Q ∈ F, R ⊆ Q ∧ ∀ p, reflexAt R p → reflexAt P p ∨ reflexAt Q p := by
  by_cases empty : P = ∅
  · refine ⟨{P},.leaf P reg (by rw [empty,empty_region_sides]; omega),?_,?_⟩
    · exact fun i _ inside => ⟨P,Set.mem_singleton P,inside⟩
    · intro R hR
      obtain rfl : R = P := Set.mem_singleton_iff.mp hR
      obtain ⟨Q,hQ⟩ := nonempty
      exact ⟨reg,by rw [empty,empty_region_sides]; omega,Q,hQ,
        by rw [empty]; exact Set.empty_subset _,fun _ hp => Or.inl hp⟩
  have shapes (Q) (hQ : Q ∈ F) := (pack.sweep Q hQ).shape
  have cover : P ⊆ ⋃ Q ∈ F, Q := by rw [pack.cover]; exact sub
  obtain ⟨finite,whole,apart,all⟩ := group_clip_geometry reg shapes cover pack.apart
  have ne : (groupClips P F).Nonempty := by
    obtain ⟨z,hz⟩ := Set.nonempty_iff_ne_empty.mpr empty
    rw [← whole] at hz
    obtain ⟨R,hR,_⟩ := Set.mem_iUnion₂.mp hz
    exact ⟨R,hR⟩
  have hkG : k ≤ G := (Nat.le_self_pow (by decide) k).trans ((by omega : k^2 ≤ 8*k^2).trans room)
  have hG : 8 ≤ G := (Nat.mul_le_mul_left 8 (pow_pos (show 0 < k from hk) 2)).trans room
  have details (R) (hR : R ∈ groupClips P F) : sides R ≤ 10*G ∧
      ∃ Q ∈ F, R ⊆ Q ∧ ∀ p, reflexAt R p → reflexAt P p ∨ reflexAt Q p := by
    obtain ⟨Q,hQ,x,_,rfl⟩ := hR
    have hBound := group_clip_complexity (x := x) reg (shapes Q hQ)
    have hQBound := (pack.sweep Q hQ).price
    have sub' : closure (interior (P ∩ Q)) ⊆ Q :=
      closure_minimal (interior_subset.trans Set.inter_subset_right) (region_isClosed (shapes Q hQ))
    exact ⟨by omega,Q,hQ,(component_sub isClosed_closure x).trans sub',
      fun _ hr => group_clip_origin reg (shapes Q hQ) hr⟩
  have tree := rim_of_tile_bags tile_bags (512*G^2) G P (groupClips P F) reg cost finite ne whole apart
    (fun R hR => ⟨(all R hR).1, (all R hR).2,
      (details R hR).1.trans (by have := Nat.le_self_pow (by decide : 2 ≠ 0) G; omega)⟩)
    ((group_clip_misses_count reg shapes pack.connected pack.apart marks).trans limit)
  refine ⟨groupClips P F,widen_tree tree (group_rim_width (by omega)),?_,
    fun R hR => ⟨(all R hR).1,details R hR⟩⟩
  intro i hi inside
  obtain ⟨Q,hQ,found⟩ := pack.located i hi
  exact group_clip_segment reg (shapes Q hQ) hQ inside found


/-- A proper frame has a nonempty group partition. -/
theorem group_pack_nonempty {ι : Type} {B : Box ℝ} {S : ι → Segment} {V : Finset ι}
    {k d : ℕ} {F : Finset Region} (pack : Packed B S V k d F) (size : proper B) : F.Nonempty := by
  obtain ⟨x,hx⟩ := box_open_nonempty size
  have inFrame := interior_subset hx
  rw [← pack.cover] at inFrame
  obtain ⟨Q,hQ,_⟩ := Set.mem_iUnion₂.mp inFrame
  exact ⟨Q,hQ⟩

theorem group_rim_of_proper {ι : Type} {B : Box ℝ} {S : ι → Segment} {V : Finset ι}
    {G k d : ℕ} {F : Finset Region} {P : Region} {M : Finset Point}
    (pack : Packed B S V k d F) (size : proper B) (hk : 1 ≤ k) (room : 8*k^2 ≤ G)
    (reg : IsRegion P) (sub : P ⊆ boxSet B) (cost : sides P ≤ 512*G^2)
    (few : {p | reflexAt P p}.ncard ≤ 2*G)
    (marks : ∀ Q ∈ F, ∃ x ∈ M, x ∈ interior Q) (limit : (M.filter (· ∈ interior P)).card ≤ G) :
    ∃ U : Set Region, RegionTree (10^100*G^8) P U ∧
      (∀ i ∈ V, points (S i) ⊆ interior P → ∃ R ∈ U, points (S i) ⊆ interior R) ∧
      ∀ R ∈ U, IsRegion R ∧ sides R ≤ 10*G ∧
        ∃ Q ∈ F, R ⊆ Q ∧ ∀ p, reflexAt R p → reflexAt P p ∨ reflexAt Q p :=
  group_rim pack (group_pack_nonempty pack size) hk room reg sub cost few marks limit

end Lax610153Proofs
