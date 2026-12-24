import Lax610153.BandMaps
import Lax610153Proofs.BandOverlay
import Lax610153Proofs.ReflectStop
import Lax610153Proofs.ClockBand

/-!
# The band cost of composing two partial matchings is additive
-/

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Copies Lax610153.Bands
open Lax610153.ItineraryWindows Lax610153.Schedules Lax610153.BandMaps
open scoped Classical

theorem mate_match {P : Lax610153.Walks.System} (p : PartialMatching P) {x y : Tick}
    (h : P x y) : mate P x = y := by
  have existsMate : ∃ z, P x z := ⟨y, h⟩
  rw [mate, dif_pos existsMate]
  exact p.1 x _ y existsMate.choose_spec h

private theorem mate_at_dom {P : Lax610153.Walks.System} {x : Tick} (hx : x ∈ dom P) :
    P x (mate P x) := by
  obtain ⟨y, hy⟩ := hx
  exact mate_go (fun stop => stop y hy)

private theorem matching_compose {P Q : Lax610153.Walks.System}
    (p : PartialMatching P) (q : PartialMatching Q) : PartialMatching (compose P Q) := by
  constructor
  · rintro x y z ⟨u, xu, uy⟩ ⟨v, xv, vz⟩
    have eq := p.1 x _ _ xu xv
    subst v
    exact q.1 u _ _ uy vz
  · rintro x y z ⟨u, yu, ux⟩ ⟨v, zv, vx⟩
    have eq := q.2 x _ _ ux vx
    subst v
    exact p.2 u _ _ yu zv

private theorem compose_on {P Q : Lax610153.Walks.System} {I J : Set Tick}
    (p : PartialMatching P) (q : PartialMatching Q) (onP : MapOn P I) (onQ : MapOn Q J) :
    MapOn (compose P Q) (I ∩ mate P ⁻¹' J) := by
  have edges {x : Tick} (hx : x ∈ I ∩ mate P ⁻¹' J) :
      compose P Q x (mate Q (mate P x)) :=
    ⟨mate P x, mate_at_dom (onP.source hx.1), mate_at_dom (onQ.source hx.2)⟩
  have mates {x : Tick} (hx : x ∈ I ∩ mate P ⁻¹' J) :
      mate (compose P Q) x = mate Q (mate P x) := mate_match (matching_compose p q) (edges hx)
  refine ⟨⟨?_, ?_⟩, fun x hx => ⟨_, edges hx⟩⟩
  · intro x hx y hy
    rw [mates hx, mates hy]
    exact onQ.localMap.fixed _ hx.2 _ hy.2
  · obtain ⟨c, pc, pr⟩ := onP.localMap.read
    obtain ⟨d, qc, qr⟩ := onQ.localMap.read
    refine ⟨fun t => d (c t), clock_comp pc qc, fun x hx => ?_⟩
    rw [mates hx, qr _ hx.2, pr _ hx.1]

theorem cost_compose {P Q : Lax610153.Walks.System} {a b : ℕ} (p : Cost P a) (q : Cost Q b) :
    Cost (compose P Q) (a + b) := by
  classical
  obtain ⟨pm, F, fs, fc, fMap⟩ := p
  obtain ⟨qm, G, gs, gc, gMap⟩ := q
  have inj : Set.InjOn (mate P) (dom P) := by
    intro x hx y hy eq
    have gy := mate_at_dom hy
    rw [← eq] at gy
    exact pm.2 _ _ _ (mate_at_dom hx) gy
  let images := (fun I => mate P '' I) '' F
  have imagePieces : Pieces images := by
    refine ⟨fs.finite.image _, ?_, ?_⟩
    · rintro _ ⟨I, hi, rfl⟩
      obtain ⟨c, clock, read⟩ := (fMap I hi).localMap.read
      exact band_image (fs.band I hi) (fMap I hi).localMap.fixed clock read
    · rintro _ ⟨I, hi, rfl⟩ _ ⟨J, hj, rfl⟩ ne
      have different : I ≠ J := fun eq => ne (congrArg (fun K => mate P '' K) eq)
      apply Set.disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, common⟩
      have eq := inj ((fMap J hj).source hy) ((fMap I hi).source hx) common
      exact Set.disjoint_left.mp (fs.apart hi hj different) hx (eq ▸ hy)
  let O := overlap images G
  obtain ⟨pieces, count⟩ := band_overlay imagePieces gs.toPieces
  let pulled (K : Set Tick) := dom P ∩ mate P ⁻¹' K
  let H := pulled '' O
  have shape {K : Set Tick} (hK : K ∈ O) :
      ∃ I ∈ F, ∃ J ∈ G, K = (mate P '' I) ∩ J ∧ pulled K = I ∩ mate P ⁻¹' J := by
    obtain ⟨_, _, ⟨I, hi, rfl⟩, J, hj, rfl⟩ := hK
    refine ⟨I, hi, J, hj, rfl, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, ⟨⟨y, hy, same⟩, hit⟩⟩
      have eq := inj ((fMap I hi).source hy) hx same
      exact ⟨eq ▸ hy, hit⟩
    · rintro ⟨hx, hit⟩
      exact ⟨(fMap I hi).source hx, ⟨⟨x, hx, rfl⟩, hit⟩⟩
  have pullBand {K : Set Tick} (hK : K ∈ O) : Band (pulled K) := by
    obtain ⟨I, hi, J, hj, cover, eq⟩ := shape hK
    obtain ⟨c, clock, read⟩ := (fMap I hi).localMap.read
    have any := (pieces.band K hK).nonempty
    rw [cover] at any
    obtain ⟨_, ⟨x, hx, rfl⟩, hit⟩ := any
    rw [eq]
    exact band_preimage (fs.band I hi) (gs.band J hj) (fMap I hi).localMap.fixed clock read ⟨x, hx, hit⟩
  have countH : H.ncard ≤ a + b :=
    (Set.ncard_image_le pieces.finite).trans (count.trans (Nat.add_le_add
      ((Set.ncard_image_le fs.finite).trans fc) gc))
  refine ⟨matching_compose pm qm, H, ⟨⟨pieces.finite.image _, ?_, ?_⟩, ?_⟩, countH, ?_⟩
  · rintro _ ⟨K, hK, rfl⟩
    exact pullBand hK
  · rintro _ ⟨K, hK, rfl⟩ _ ⟨J, hJ, rfl⟩ ne
    have neq : K ≠ J := fun eq => ne (congrArg pulled eq)
    exact Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (pieces.apart hK hJ neq) hx.2 hy.2
  · ext x
    constructor
    · rintro ⟨_, ⟨K, hK, rfl⟩, hx⟩
      obtain ⟨I, hi, J, hj, _, eq⟩ := shape hK
      change x ∈ pulled K at hx
      rw [eq] at hx
      exact (compose_on pm qm (fMap I hi) (gMap J hj)).source hx
    · rintro ⟨y, z, hP, hQ⟩
      have hx : x ∈ dom P := ⟨z, hP⟩
      have hy : mate P x ∈ dom Q := ⟨y, (mate_match pm hP).symm ▸ hQ⟩
      have hxF := hx
      rw [← fs.union] at hxF
      rw [← gs.union] at hy
      obtain ⟨I, hi, xi⟩ := hxF
      obtain ⟨J, hj, xj⟩ := hy
      let K := (mate P '' I) ∩ J
      have inK : mate P x ∈ K := ⟨Set.mem_image_of_mem _ xi, xj⟩
      have hK : K ∈ O := ⟨⟨mate P x, inK⟩, mate P '' I, Set.mem_image_of_mem _ hi, J, hj, rfl⟩
      exact ⟨pulled K, Set.mem_image_of_mem _ hK, hx, inK⟩
  · rintro _ ⟨K, hK, rfl⟩
    obtain ⟨I, hi, J, hj, _, eq⟩ := shape hK
    rw [eq]
    exact compose_on pm qm (fMap I hi) (gMap J hj)

end Lax610153Proofs
