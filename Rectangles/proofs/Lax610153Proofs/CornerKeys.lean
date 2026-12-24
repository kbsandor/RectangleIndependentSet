import Lax610153Proofs.Classification
import Lax610153Proofs.SectorTiles
import Lax610153Proofs.SectorCard

/-!
# The complete list of tile corners

Record a point together with the quadrant pointing into the tile.
The same key cannot come from two distinct tiles. A mixed key is
precisely one of the two keys at an incoming tip.
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}

theorem tile_key_injective (c : Plan B D M E F L) : Set.InjOn tileKey (allCorners F) := by
  rintro ⟨R,d⟩ hr ⟨Q,e⟩ hq eq
  obtain ⟨hp,rfl⟩ : corner R d = corner Q e ∧ d = e := Prod.mk.inj eq
  exact Prod.ext (common_sector c hr.1 hq.1 hp) rfl

theorem stop_key_injective (c : Plan B D M E F L) :
    Set.InjOn stopKey (E ×ˢ Set.univ) := by
  rintro ⟨w,a⟩ hw ⟨v,b⟩ hv eq
  obtain ⟨pt,dir⟩ : stopAt w = stopAt v ∧ atStop w a = atStop v b := Prod.mk.inj eq
  have same : w = v := stop_injective c.diagram c.done.1 hw.1 hv.1 pt
  subst v
  exact Prod.ext rfl (at_stop_injective _ dir)

theorem mixed_keys (c : Plan B D M E F L) :
    tileKey '' changes F L = stopKey '' (E ×ˢ Set.univ) := by
  ext z
  constructor
  · rintro ⟨⟨R,d⟩,⟨hr,mix⟩,rfl⟩
    obtain ⟨w,hw,eq⟩ := (corner_mixed_iff c hr d).mp mix
    have sec := tile_sector ((c.tiles R).mp hr) d
    rw [← eq] at sec
    obtain ⟨a,ha⟩ := (stop_sector_iff c.diagram c.done hw d).mp sec
    exact ⟨⟨w,a⟩,⟨hw,trivial⟩,Prod.ext eq ha⟩
  · rintro ⟨⟨w,a⟩,⟨hw,_⟩,rfl⟩
    obtain ⟨R,⟨hr,eq⟩,_⟩ := incident_stop c hw a
    exact ⟨⟨R,atStop w a⟩,⟨hr,(corner_mixed_iff c hr _).mpr ⟨w,hw,eq.symm⟩⟩,Prod.ext eq rfl⟩

theorem mixed_count (c : Plan B D M E F L) :
    ∑ R ∈ F, mixed (L R) = 2 * E.ncard := by
  have sub : changes F L ⊆ allCorners F := fun _ hz => ⟨hz.1,trivial⟩
  have inj := (tile_key_injective c).mono sub
  rw [← corner_sum F L]
  change (changes F L).ncard = _
  rw [← inj.ncard_image,mixed_keys c,(stop_key_injective c).ncard_image,
    product_count (drawn_info c.done.1).1,Fintype.card_bool,Nat.mul_comm]

variable {f : Rod → Point}

theorem base_coordinates (c : Plan B D M E F L) :
    ∃ f : Rod → Point, ∀ i ∈ D \ M, Base M i (f i) := by
  classical
  have somePt (i : Rod) : ∃ p, i ∈ D \ M → Base M i p := by
    by_cases hi : i ∈ D \ M
    · obtain ⟨p,hp,_⟩ := base_unique c.diagram c.spines hi
      exact ⟨p,fun _ => hp⟩
    exact ⟨(0,0),fun h => (hi h).elim⟩
  exact Classical.axiomOfChoice somePt

theorem crossing_key_injective (c : Plan B D M E F L) (base : ∀ i ∈ D \ M, Base M i (f i)) :
    Set.InjOn (baseKey f) ((D \ M) ×ˢ Set.univ) := by
  rintro ⟨i,a⟩ hi ⟨j,b⟩ hj eq
  obtain ⟨pt,rfl⟩ : f i = f j ∧ a = b := Prod.mk.inj eq
  have atJ := base j hj.1
  rw [← pt] at atJ
  exact Prod.ext (base_injective c.diagram c.spines hi.1 hj.1 (base i hi.1) atJ) rfl

theorem all_keys (c : Plan B D M E F L) (base : ∀ i ∈ D \ M, Base M i (f i)) :
    tileKey '' allCorners F = frameKey B '' Set.univ ∪ stopKey '' (E ×ˢ Set.univ) ∪
      baseKey f '' ((D \ M) ×ˢ Set.univ) := by
  ext z
  constructor
  · rintro ⟨⟨R,d⟩,hr,rfl⟩
    rcases classify_corner c hr.1 d with fr | ⟨w,hw,a,pt,dir⟩ | ⟨i,hi,hp⟩
    · exact Or.inl (Or.inl ⟨d,trivial,Prod.ext fr.symm rfl⟩)
    · exact Or.inl (Or.inr ⟨⟨w,a⟩,⟨hw,trivial⟩,Prod.ext pt dir⟩)
    · have eq := (base_unique c.diagram c.spines hi).unique (base i hi) hp
      exact Or.inr ⟨⟨i,d⟩,⟨hi,trivial⟩,Prod.ext eq rfl⟩
  · rintro ((⟨d,_,rfl⟩ | h) | ⟨⟨i,d⟩,hi,rfl⟩)
    · obtain ⟨R,⟨hr,eq⟩,_⟩ := tile_at_sector c (frame_sector c.size D E d)
      exact ⟨⟨R,d⟩,⟨hr,trivial⟩,Prod.ext eq rfl⟩
    · rw [← mixed_keys c] at h
      exact Set.image_mono (show changes F L ⊆ allCorners F from fun _ hz => ⟨hz.1,trivial⟩) h
    · obtain ⟨R,⟨hr,eq⟩,_⟩ := tile_at_sector c (base_sector c.diagram c.spines hi.1 (base i hi.1) E d)
      exact ⟨⟨R,d⟩,⟨hr,trivial⟩,Prod.ext eq rfl⟩

end Lax610153Proofs
