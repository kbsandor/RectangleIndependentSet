import Lax610153Proofs.PairingTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Regions Lax610153.Extensions
open Lax610153.Groups Lax610153.Patterns Lax610153.Panels Lax610153.Banks
open Lax610153.Arms Lax610153.Ports Lax610153.PanelLemma Lax610153.Sweeps

private theorem facing_endpoints {R : Cell} {i : Rod} {x : ℝ} (size : proper R)
    (hx : along i.bar x ∈ boxSet R) :
    (positive i R → (normalAxis R i.bar.vertical).lo = i.bar.level) ∧
    (negative i R → (normalAxis R i.bar.vertical).hi = i.bar.level) := by
  have lower : (R.x.lo, R.y.lo) ∈ boxSet R := ⟨⟨le_rfl, size.1.le⟩, le_rfl, size.2.le⟩
  have upper : (R.x.hi, R.y.hi) ∈ boxSet R := ⟨⟨size.1.le, le_rfl⟩, size.2.le, le_rfl⟩
  constructor
  · intro pos
    have h := pos _ lower
    cases hv : i.bar.vertical
    · exact le_antisymm (by simpa [along, hv, normalAxis] using hx.2.1)
        (by simpa [coord, hv, normalAxis] using h)
    · exact le_antisymm (by simpa [along, hv, normalAxis] using hx.1.1)
        (by simpa [coord, hv, normalAxis] using h)
  · intro neg
    have h := neg _ upper
    cases hv : i.bar.vertical
    · exact le_antisymm (by simpa [coord, hv, normalAxis] using h)
        (by simpa [along, hv, normalAxis] using hx.2.2)
    · exact le_antisymm (by simpa [coord, hv, normalAxis] using h)
        (by simpa [along, hv, normalAxis] using hx.1.2)

private theorem axis_length {R : Cell} (size : proper R) (v : Bool) :
    (normalAxis R v).lo < (normalAxis R v).hi := by
  cases v
  · exact size.2
  · exact size.1

private theorem strip_point_in_area {C : Set Cell} {R : Cell} {v : Bool} {x y : ℝ}
    (hr : R ∈ C) (normal : y ∈ Set.Ioo (normalAxis R v).lo (normalAxis R v).hi)
    (tangent : x ∈ Set.Ioo (normalAxis R (!v)).lo (normalAxis R (!v)).hi) :
    pair v y x ∈ interior (area C) := by
  have inArea : openBox R ⊆ interior (area C) := by
    refine interior_maximal ?_ (isOpen_Ioo.prod isOpen_Ioo)
    intro p hp
    exact Set.mem_iUnion₂.mpr ⟨R, hr, Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩
  apply inArea
  cases v
  · exact ⟨tangent, normal⟩
  · exact ⟨normal, tangent⟩

/-- Groups with disjoint interiors have disjoint port interiors on the same
side of a supporting spine. -/
theorem group_ports_apart {C K : Set Cell} {i : Rod} (fc : C.Finite) (fk : K.Finite)
    (sc : ∀ R ∈ C, proper R) (sk : ∀ R ∈ K, proper R)
    (apart : Disjoint (interior (area C)) (interior (area K))) (same : sameBank C K i) :
    Disjoint (interior (port C i)) (interior (port K i)) := by
  apply Set.disjoint_left.mpr
  intro z zc zk
  let low (R : Cell) := (normalAxis R (!i.bar.vertical)).lo
  let high (R : Cell) := (normalAxis R (!i.bar.vertical)).hi
  let ends := low '' (C ∪ K) ∪ high '' (C ∪ K)
  have finite : ends.Finite := ((fc.union fk).image low).union ((fc.union fk).image high)
  have dense : Dense endsᶜ := by
    simpa [Set.sdiff_eq] using dense_univ.sdiff_finite finite
  obtain ⟨x, avoid, xc, xk⟩ := dense.exists_mem_open (isOpen_interior.inter isOpen_interior) ⟨z, zc, zk⟩
  obtain ⟨R, hr, rFace, rx⟩ := interior_subset xc
  obtain ⟨Q, hq, qFace, qx⟩ := interior_subset xk
  have strict {T : Cell} (ht : T ∈ C ∪ K) (hx : x ∈ spanOf T i.bar.vertical) :
      x ∈ Set.Ioo (low T) (high T) :=
    ⟨lt_of_le_of_ne hx.1 (fun eq => avoid (Or.inl ⟨T, ht, eq⟩)),
      lt_of_le_of_ne hx.2 (fun eq => avoid (Or.inr ⟨T, ht, eq.symm⟩))⟩
  have rEnds := facing_endpoints (sc R hr) (box_on_line (sc R hr) rFace rx)
  have qEnds := facing_endpoints (sk Q hq) (box_on_line (sk Q hq) qFace qx)
  let I := normalAxis R i.bar.vertical
  let J := normalAxis Q i.bar.vertical
  have lr : I.lo < I.hi := axis_length (sc R hr) i.bar.vertical
  have lq : J.lo < J.hi := axis_length (sk Q hq) i.bar.vertical
  have cross : ∃ y, y ∈ Set.Ioo I.lo I.hi ∧ y ∈ Set.Ioo J.lo J.hi := by
    rcases same with ⟨posC, posK⟩ | ⟨negC, negK⟩
    · have rl : I.lo = i.bar.level := rEnds.1 (posC R hr)
      have ql : J.lo = i.bar.level := qEnds.1 (posK Q hq)
      obtain ⟨y, hy, stops⟩ := exists_between (lt_min (rl ▸ lr) (ql ▸ lq))
      exact ⟨y, ⟨rl ▸ hy, stops.trans_le (min_le_left _ _)⟩,
        ⟨ql ▸ hy, stops.trans_le (min_le_right _ _)⟩⟩
    · have ru : I.hi = i.bar.level := rEnds.2 (negC R hr)
      have qu : J.hi = i.bar.level := qEnds.2 (negK Q hq)
      obtain ⟨y, starts, hy⟩ := exists_between (max_lt (ru ▸ lr) (qu ▸ lq))
      exact ⟨y, ⟨(le_max_left _ _).trans_lt starts, ru ▸ hy⟩,
        ⟨(le_max_right _ _).trans_lt starts, qu ▸ hy⟩⟩
  obtain ⟨y, yr, yq⟩ := cross
  exact Set.disjoint_left.mp apart (strip_point_in_area hr yr (strict (Or.inl hr) rx))
    (strip_point_in_area hq yq (strict (Or.inr hq) qx))

end Lax610153Proofs
