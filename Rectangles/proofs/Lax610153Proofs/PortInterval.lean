import Lax610153.Ports
import Lax610153Proofs.MixedResults

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Lines Lax610153.Tiling Lax610153.Mixed
open Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Atlas
open Lax610153.Patterns Lax610153.Panels Lax610153.Orders Lax610153.Arms Lax610153.Ports

/-- A closed subset of an interval is order-connected if it misses only finitely
many points of the interval. -/
theorem fill_finite_gaps {P J H : Set ℝ} (closed : IsClosed P) (ord : J.OrdConnected)
    (small : H.Finite) (sub : P ⊆ J) (cover : J ⊆ P ∪ H) : P.OrdConnected := by
  have denseCompl : Dense (Hᶜ) := by
    simpa [Set.sdiff_eq] using dense_univ.sdiff_finite small
  apply Set.ordConnected_of_Ioo
  intro x hx y hy _
  have subset : Set.Ioo x y \ H ⊆ P := by
    intro z hz
    exact (cover (ord.out (sub hx) (sub hy) (Set.Ioo_subset_Icc_self hz.1))).resolve_right hz.2
  have near : Set.Ioo x y ⊆ closure (Set.Ioo x y \ H) :=
    denseCompl.open_subset_closure_inter isOpen_Ioo
  exact near.trans (closure_minimal subset closed)

private theorem port_union (C : Set Cell) (i : Rod) :
    port C i = ⋃ R ∈ {R ∈ C | Faces R i}, spanOf R i.bar.vertical := by
  ext x
  constructor
  · rintro ⟨R, hR, face, hx⟩
    exact Set.mem_iUnion₂.mpr ⟨R, ⟨hR, face⟩, hx⟩
  · intro hx
    obtain ⟨R, ⟨hR, face⟩, hxR⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨R, hR, face, hxR⟩

theorem port_compact {C : Set Cell} (fin : C.Finite) (i : Rod) : IsCompact (port C i) := by
  rw [port_union]
  exact (fin.sep _).isCompact_biUnion fun _ _ => isCompact_Icc

theorem port_closed {C : Set Cell} (fin : C.Finite) (i : Rod) : IsClosed (port C i) :=
  (port_compact fin i).isClosed

/-- A nonempty, order-connected port spans a closed interval of positive length. -/
theorem port_ends {C : Set Cell} {i : Rod} (fin : C.Finite)
    (r : ∀ R ∈ C, proper R) (ne : (port C i).Nonempty) (ord : (port C i).OrdConnected) :
    ∃ a b, a < b ∧ port C i = Set.Icc a b := by
  have compact := port_compact fin i
  obtain ⟨a, ha⟩ := compact.exists_isLeast ne
  obtain ⟨b, hb⟩ := compact.exists_isGreatest ne
  obtain ⟨_, R, hR, face, _⟩ := ne
  let I := normalAxis R (!i.bar.vertical)
  have size := r R hR
  have gap : I.lo < I.hi := by
    cases hv : i.bar.vertical
    · simpa [I, hv, normalAxis] using size.1
    · simpa [I, hv, normalAxis] using size.2
  have lo : I.lo ∈ port C i := ⟨R, hR, face, le_rfl, gap.le⟩
  have hi : I.hi ∈ port C i := ⟨R, hR, face, gap.le, le_rfl⟩
  refine ⟨a, b, (ha.2 lo).trans_lt (gap.trans_le (hb.2 hi)), ?_⟩
  exact Set.Subset.antisymm (fun _ hx => ⟨ha.2 hx, hb.2 hx⟩) (ord.out ha.1 hb.1)

end Lax610153Proofs
