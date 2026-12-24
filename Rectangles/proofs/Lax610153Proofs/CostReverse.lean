import Lax610153.BandMaps
import Lax610153Proofs.BandOverlay
import Lax610153Proofs.ReflectStop
import Lax610153Proofs.ClockBand
import Lax610153Proofs.ClockLaws

namespace Lax610153Proofs
open Lax610153.BandMaps Lax610153.Bands Lax610153.Copies Lax610153.TimeRanges
open Lax610153.ItineraryWindows Lax610153.Walks

private theorem reverse_mate_of_edge {P : Lax610153.Walks.System} (matchP : PartialMatching P)
    {x y : Tick} (edge : P x y) : mate P x = y := by
  have active : ∃ z, P x z := ⟨y, edge⟩
  rw [mate, dif_pos active]
  exact matchP.1 x _ y active.choose_spec edge

theorem cost_reverse {P : Lax610153.Walks.System} {a : ℕ} (p : Cost P a) :
    Cost (Function.swap P) a := by
  obtain ⟨matchP, F, split, count, maps⟩ := p
  have matchInv : PartialMatching (Function.swap P) := ⟨matchP.2, matchP.1⟩
  have edgeAt {x : Tick} (hx : x ∈ dom P) : P x (mate P x) := by
    obtain ⟨y, hy⟩ := hx
    rw [reverse_mate_of_edge matchP hy]
    exact hy
  have undo {x : Tick} (hx : x ∈ dom P) : mate (Function.swap P) (mate P x) = x :=
    reverse_mate_of_edge matchInv (edgeAt hx)
  let F' := (fun I : Set Tick => mate P '' I) '' F
  have parts : Pieces F' := by
    refine ⟨split.finite.image _, ?_, ?_⟩
    · rintro _ ⟨I, hI, rfl⟩
      have map := (maps I hI).localMap
      obtain ⟨c, clock, read⟩ := map.read
      exact band_image (split.band I hI) map.fixed clock read
    · rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩ distinct
      have ne : I ≠ J := fun eq => distinct (congrArg (fun K : Set Tick => mate P '' K) eq)
      apply Set.disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, eq⟩
      have edgeX := edgeAt ((maps I hI).source hx)
      have edgeY := edgeAt ((maps J hJ).source hy)
      rw [eq] at edgeY
      have same := matchP.2 (mate P x) x y edgeX edgeY
      exact Set.disjoint_left.mp (split.apart hI hJ ne) hx (same.symm ▸ hy)
  have cover : ⋃₀ F' = dom (Function.swap P) := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, ⟨I, hI, rfl⟩, y, hy, rfl⟩ := Set.mem_sUnion.mp hx
      exact ⟨y, edgeAt ((maps I hI).source hy)⟩
    · rintro ⟨y, hy⟩
      have member : y ∈ ⋃₀ F := by
        rw [split.union]
        exact ⟨x, hy⟩
      obtain ⟨I, hI, yI⟩ := Set.mem_sUnion.mp member
      exact Set.mem_sUnion.mpr ⟨mate P '' I, ⟨I, hI, rfl⟩,
        y, yI, reverse_mate_of_edge matchP hy⟩
  refine ⟨matchInv, F', ⟨parts, cover⟩, (Set.ncard_image_le split.finite).trans count, ?_⟩
  rintro _ ⟨I, hI, rfl⟩
  have onI := maps I hI
  obtain ⟨c, clock, read⟩ := onI.localMap.read
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [undo (onI.source hx), undo (onI.source hy)]
    exact (split.band I hI).fixed x hx y hy
  · refine ⟨Function.invFun c, clock_inv clock, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [undo (onI.source hx), read x hx]
    exact (Function.leftInverse_invFun clock.bij.1 (time x)).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, edgeAt (onI.source hx)⟩

end Lax610153Proofs
