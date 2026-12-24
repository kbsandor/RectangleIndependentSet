import Lax610153.Patterns

/-!
---
title: Data for counting tile corners
type: definition
---
This packages the labelled tiling already constructed from a drawing.
The counting identities and all incidences are derived from these fields.
-/

namespace Lax610153.Atlas
open Lax610153.Definitions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Rotate Lax610153.Mixed Lax610153.Groups Lax610153.Sectors

structure Plan (B : Cell) (D M : Set Rod) (E : Set Stroke)
    (F : Finset Cell) (L : Cell → Labels) : Prop where
  size : proper B
  diagram : Diagram B D
  spines : SpinesOf D M
  done : Complete B D E
  tiles : ∀ R, R ∈ F ↔ Tile B (walls B D E) R
  labels : ∀ R (t : Tile B (walls B D E) R), labelled B D E R t.size (L R)

abbrev SectorKey := Point × Dir

def tileKey (z : Incidence) : SectorKey := (corner z.1 z.2, z.2)

def frameKey (B : Cell) (d : Dir) : SectorKey := (corner B d, d)

noncomputable def stopKey (z : Stroke × Bool) : SectorKey := (stopAt z.1, atStop z.1 z.2)

def baseKey (f : Rod → Point) (z : Rod × Dir) : SectorKey := (f z.1, z.2)

def allCorners (F : Finset Cell) : Set Incidence := (F : Set Cell) ×ˢ Set.univ

def changes (F : Finset Cell) (L : Cell → Labels) : Set Incidence :=
  {z | z.1 ∈ F ∧ MixedAt (L z.1) z.2}

end Lax610153.Atlas
