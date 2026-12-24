import Lax610153Proofs.TestBands
import Lax610153Proofs.TableDomains
import Lax610153Proofs.ClockBand

namespace Lax610153Proofs
open Lax610153.Bands Lax610153.Walks Lax610153.Groups Lax610153.TimeRanges
open Lax610153.Versions Lax610153.Predecessor Lax610153.Orientation Lax610153.Paths

/-- Tests for the smaller system's domain give constant stop conditions.
The common table's domains also identify the arrival copy. -/
theorem domain_charts {B : Cell} {A : Source B} {m s : ℕ} (r : Record A m s)
    {P : Lax610153.Walks.System} (sub : ∀ x y, P x y → r.P x y)
    (F : Set (Set Tick)) (fin : F.Finite) (bands : ∀ I ∈ F, Band I ∧ I ⊆ states r)
    (dom : ∀ x, x ∈ ⋃₀ F ↔ ∃ y, P x y) :
    ∃ G, Charts (states r) P G ∧ G.ncard ≤ 24 * (F.ncard + 2 * r.D.ncard) + 6 * A.U.ncard := by
  classical
  obtain ⟨D, df, dc, tableBand, tableDom⟩ := table_domains r
  let E := F ∪ D
  have ef : E.Finite := fin.union df
  have basic (J : Set Tick) (hj : J ∈ E) : Band J ∧ J ⊆ states r := by
    rcases hj with h | h
    · exact bands J h
    · exact ⟨(tableBand J h).1, (tableBand J h).2.1⟩
  choose! origin memOrigin using fun J (hj : J ∈ E) => (basic J hj).1.nonempty
  let panel (J : Set Tick) := (origin J).1.1
  let W (J : Set Tick) := time '' J
  have spans (J : Set Tick) (hj : J ∈ E) : (W J).Nonempty ∧ (W J).OrdConnected ∧
      W J ⊆ Set.Icc (r.R.lo (panel J)) (r.R.hi (panel J)) := by
    have b := basic J hj
    refine ⟨b.1.nonempty.image _, time_band b.1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have eq : t.1.1 = panel J := (b.1.fixed t ht (origin J) (memOrigin J hj)).1
    exact eq ▸ (b.2 ht).2
  obtain ⟨G, split, size, stationary⟩ := test_bands r E ef panel W spans
  have stable {I : Set Tick} (hI : I ∈ G) {x y : Tick} (hx : x ∈ I) (hy : y ∈ I)
      {J : Set Tick} (hj : J ∈ E) {u v : Tick} (xu : u.1 = x.1) (yv : v.1 = y.1)
      (uv : sameCopy u v) : u ∈ J ↔ v ∈ J := by
    have step {x y u v : Tick} (hx : x ∈ I) (hy : y ∈ I)
        (xu : u.1 = x.1) (yv : v.1 = y.1) (same : sameCopy u v) (hu : u ∈ J) : v ∈ J := by
      have b := (basic J hj).1
      have axis : u.1.1 = panel J := (b.fixed u hu (origin J) (memOrigin J hj)).1
      have eqX : time u = time x := congrArg Prod.snd xu
      have eqY : time v = time y := congrArg Prod.snd yv
      have tx : time x ∈ W J := eqX ▸ Set.mem_image_of_mem time hu
      have ty := (stationary I hI x hx y hy J hj ((congrArg Prod.fst xu).symm.trans axis)).mp tx
      exact from_time b hu same (eqY.symm ▸ ty)
    exact ⟨step hx hy xu yv uv, step hy hx yv xu ⟨uv.1.symm, uv.2.symm⟩⟩
  have stops {I : Set Tick} (hI : I ∈ G) {x y : Tick} (hx : x ∈ I) (hy : y ∈ I)
      {u v : Tick} (xu : u.1 = x.1) (yv : v.1 = y.1)
      (uv : sameCopy u v) : stop P u ↔ stop P v := by
    have domain : u ∈ ⋃₀ F ↔ v ∈ ⋃₀ F := by
      constructor
      · intro hu
        obtain ⟨J, hJ, huJ⟩ := Set.mem_sUnion.mp hu
        exact Set.mem_sUnion.mpr ⟨J, hJ, (stable hI hx hy (Or.inl hJ) xu yv uv).mp huJ⟩
      · intro hv
        obtain ⟨J, hJ, hvJ⟩ := Set.mem_sUnion.mp hv
        exact Set.mem_sUnion.mpr ⟨J, hJ, (stable hI hx hy (Or.inl hJ) xu yv uv).mpr hvJ⟩
    have enabled := (dom u).symm.trans (domain.trans (dom v))
    simpa only [stop, not_exists] using not_congr enabled
  refine ⟨G, ⟨split, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro I hI x hx y hy
    have same := (split.band I hI).fixed x hx y hy
    exact stops hI hx hy rfl rfl ⟨same.1, congrArg Bool.not same.2⟩
  · intro I hI x hx y hy
    exact stops hI hx hy rfl rfl ((split.band I hI).fixed x hx y hy)
  · intro I hI x hx y hy u v xu yv
    obtain ⟨J, hJ, xJ⟩ := Set.mem_sUnion.mp ((tableDom x).mpr ⟨u, sub x u xu⟩)
    have yJ := (stable hI hx hy (Or.inr hJ) rfl rfl ((split.band I hI).fixed x hx y hy)).mp xJ
    exact (tableBand J hJ).2.2 x xJ y yJ u v (sub x u xu) (sub y v yv)
  · intro x y xy
    exact pair_inside r x y (sub x y xy)
  · intro x hx
    exact hx
  · have bound := Set.ncard_union_le F D
    change G.ncard ≤ _
    change G.ncard ≤ 24 * (F ∪ D).ncard + 6 * A.U.ncard at size
    omega

/-- The common system itself is charted using its two directed domains per arc. -/
theorem common_charts {B : Cell} {A : Source B} {m s : ℕ} (r : Record A m s) :
    ∃ G, Charts (states r) r.P G ∧ G.ncard ≤ 96 * r.D.ncard + 6 * A.U.ncard := by
  obtain ⟨F, fin, countF, pieces, dom⟩ := table_domains r
  obtain ⟨G, charts, countG⟩ :=
    domain_charts r (fun _ _ h => h) F fin (fun I hi => ⟨(pieces I hi).1, (pieces I hi).2.1⟩) dom
  exact ⟨G, charts, by omega⟩

end Lax610153Proofs
