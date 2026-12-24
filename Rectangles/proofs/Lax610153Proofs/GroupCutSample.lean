import Lax610153.GroupSweep
import Lax610153Proofs.GenericPanel
import Lax610153Proofs.SlabChain
import Lax610153Proofs.CornerSupport

/-! A finite sample of the prefix chain suffices for arbitrary marks. -/
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Spines
open Lax610153.SweepCharges Lax610153.GroupSweep
open scoped Classical

variable {ι : Type} {S : ι → Segment} {V : Finset ι} {k d : ℕ} {P : Region}

/-- One generic frontier event in each sample neighborhood. Neither
the mark set nor the segment coordinates need be generic. -/
theorem sample_group_prefixes (sweep : Swept S V k d P)
    (B : ι → Region) (neighborhood : ∀ i ∈ V,
      IsOpen (B i) ∧ (B i).Nonempty ∧ B i ⊆ interior P) :
    ∃ D : Finset Region,
      (∀ A ∈ D, IsRegion A ∧ A ⊆ P ∧ sides A ≤ k) ∧
      (∀ A ∈ D, ∀ C ∈ D, A ⊆ C ∨ C ⊆ A) ∧
      (∀ A ∈ D, ∃ E : Finset ι, E.card ≤ k*d ∧ ∀ i ∈ V, i ∉ E → respects (S i) A) ∧
      (∀ i ∈ V, ∃ A ∈ D, ∃ z ∈ B i, z ∈ frontier A) := by
  obtain ⟨U,data,nested,⟨Z,count,events⟩,charges⟩ := sweep.sweep
  have pick (i : ι) (hi : i ∈ V) : ∃ A ∈ U, ∃ z ∈ B i, z ∈ frontier A := by
    obtain ⟨op,ne,sub⟩ := neighborhood i hi
    obtain ⟨z,hz,hx,hy⟩ := generic_open_point op ne count
    obtain ⟨A,hA,front⟩ := events z (sub hz) hx hy
    exact ⟨A,hA,z,hz,front⟩
  choose! A mem hit using pick
  have sub : ∀ R ∈ V.image A, R ∈ U := by
    intro R hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    exact mem i hi
  exact ⟨V.image A,fun R hr => data R (sub R hr),
    fun R hr T ht => nested R (sub R hr) T (sub T ht),
    fun R hr => charges R (sub R hr),
    fun i hi => ⟨A i,Finset.mem_image_of_mem _ hi,hit i hi⟩⟩

private theorem crosses_region {B G : Region} (connected : IsPreconnected B)
    (meets : ∃ p ∈ B, p ∈ interior G) (leaves : ∃ q ∈ B, q ∉ interior G) :
    ∃ z ∈ B, z ∈ frontier G := by
  by_contra! avoid
  have alt (x : Point) (hx : x ∈ B) (miss : x ∉ interior G) : x ∈ (closure G)ᶜ :=
    fun hit => avoid x hx ⟨hit,miss⟩
  obtain ⟨p,hp,hg⟩ := meets
  obtain ⟨q,hq,out⟩ := leaves
  have cover : B ⊆ interior G ∪ (closure G)ᶜ :=
    fun x hx => or_iff_not_imp_left.mpr (alt x hx)
  obtain ⟨z,_,inside,away⟩ := connected _ _ isOpen_interior isClosed_closure.isOpen_compl
    cover ⟨p,hp,hg⟩ ⟨q,hq,alt q hq out⟩
  exact away (subset_closure (interior_subset inside))

/-- In a gap between consecutive sampled prefixes, a segment which
respects both cuts but meets the guard is wholly in its interior. Its
sample neighborhood also reaches a prefix frontier outside that
interior, so it crosses the guard boundary. -/
theorem sampled_guard_crossing {B L R A : Region} {s : Segment}
    (closedL : IsRegion L) (closedR : IsRegion R)
    (either : A ⊆ L ∨ R ⊆ A) (regA : IsRegion A)
    (event : ∃ z ∈ B, z ∈ frontier A)
    (connected : IsPreconnected B) (meet : ∃ p ∈ B, p ∈ points s)
    (left : respects s L) (right : respects s R)
    (bad : ¬ Disjoint (points s) (closure (R \ L))) :
    ∃ z ∈ B, z ∈ frontier (closure (R \ L)) := by
  have outer : closure (R \ L) ⊆ R :=
    closure_minimal Set.sdiff_subset (region_isClosed closedR)
  have avoid : Disjoint (R \ L) (interior L) :=
    Set.disjoint_sdiff_left.mono_right interior_subset
  have cut : Disjoint (closure (R \ L)) (interior L) := avoid.closure_left isOpen_interior
  have lower := left.resolve_left (fun all => bad (cut.symm.mono_left all))
  have upper := right.resolve_right (fun miss => bad (miss.mono_right outer))
  apply crosses_region connected
  · obtain ⟨p,hp,hs⟩ := meet
    have included : interior R ∩ Lᶜ ⊆ closure (R \ L) :=
      fun _ h => subset_closure ⟨interior_subset h.1,h.2⟩
    exact ⟨p,hp,interior_maximal included (isOpen_interior.inter
      (region_isClosed closedL).isOpen_compl) ⟨upper hs,Set.disjoint_left.mp lower hs⟩⟩
  · obtain ⟨z,hz,hA⟩ := event
    refine ⟨z,hz,fun h => ?_⟩
    rcases either with first | last
    · exact Set.disjoint_left.mp (slab_interior_avoids closedL) h
        (first (closure_minimal (Set.Subset.refl _) (region_isClosed regA) hA.1))
    · exact hA.2 (interior_mono (outer.trans last) h)

/-- Two prefix charges and the guard-frontier count are polynomial
in the original prefix width. -/
theorem sampled_guard_bound (hk : 1 ≤ k) (hd : 1 ≤ d) :
    k ≤ 18*k^2 ∧ k*d+k*d+2*(8*k^2) ≤ (18*k^2)*d := by
  have sqle : k ≤ k^2 := by rw [sq]; exact Nat.le_mul_of_pos_left k hk
  refine ⟨sqle.trans (Nat.le_mul_of_pos_left _ (by decide)),?_⟩
  have cost := Nat.mul_le_mul_right d sqle
  exact (Nat.add_le_add (Nat.add_le_add cost cost)
    (Nat.le_mul_of_pos_right _ hd)).trans_eq (by ring)

theorem sweep_of_subfamily {T : Finset ι} (sweep : Swept S V k d P)
    (sub : T ⊆ V) : Swept S T k d P := by
  obtain ⟨U,data,nested,event,charges⟩ := sweep.sweep
  refine ⟨sweep.shape,sweep.price,U,data,nested,event,fun A ha => ?_⟩
  obtain ⟨E,bound,good⟩ := charges A ha
  exact ⟨E,bound,fun i hi => good i (sub hi)⟩

end Lax610153Proofs
