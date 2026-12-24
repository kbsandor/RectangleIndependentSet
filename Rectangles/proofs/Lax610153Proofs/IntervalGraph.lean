import Lax610153Proofs.ReadArcs
import Lax610153Proofs.ContinueArcs

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Shapes Lax610153.ChainShapes
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs
open Lax610153.Sweeps Lax610153.Schedules Lax610153.Transfer
open Lax610153.Pieces
open Lax610153.Copies Lax610153.Provisional
open Lax610153.Transport
open Lax610153.Slices
open Lax610153.TimeRanges Lax610153.Update
open Lax610153.Subdivision Lax610153.Children Lax610153.Refinement

variable {B R : Cell} {A : Source B} {N : Layout B} {C K : Set Cell} {w u : Stroke} {x t : ℝ} {i j : Rod}
variable {s : Slot} {I : Set Slot} {Q : Set Cell} {m : Motion}
variable {p r : Child} {G : Lax610153.Children.Family A N}
variable {z y : Entry × Entry} {H : Entry → Set ℝ}
variable {ι : Type} {S : ι → Segment} {q r' : State ι} {g : Rules ι} {d : ℕ}
variable {J L : Entry × Entry → Set ℝ} {T : Source B}

open Lax610153.Walks
variable {R' V : Ranges} {P : Lax610153.Walks.System}

open Lax610153.Required
open Lax610153.Intervals
variable {D D' : Set Arc} {e e' : Arc} {a b c : Tick}

theorem transfer_at (next : Next G T) (h : z ∈ links G) (hx : x ∈ J z) :
    change G J R' V (readAt A R' z.1 x) (readAt T V z.2 x) := by
  refine ⟨(z.1,priorReading A z.1 x),(z.2,G.clockAt z.2 x),⟨h,x,hx,rfl,rfl⟩,rfl,?_⟩
  rw [readAt,priorReading,next.motions]
  rfl

theorem source_of_transfer (next : Next G T) (bnd : Bounded G H J L R' V)
    {i : Entry} (hi : i ∈ entries A.U A.P) (h : change G J R' V (readAt A R' i x) b) :
    ∃ z ∈ links G, i = z.1 ∧ x ∈ J z ∧ readAt T V z.2 x = b := by
  obtain ⟨⟨j,s⟩,⟨k,t⟩,edge,eq,rfl⟩ := h
  obtain ⟨entry,_⟩ := (bnd.linksIn _ _ edge).1
  obtain ⟨hz,u,hu,e,f⟩ := edge
  change priorReading A j u = s at e
  change G.clockAt k u = t at f
  subst s t
  obtain ⟨ij,xu⟩ := read_unique bnd.old hi entry
    (show readAt A R' i x = readAt A R' j u from eq.symm)
  subst u
  refine ⟨(j,k),hz,ij,hu,?_⟩
  rw [readAt,priorReading,next.motions]
  rfl

theorem carried_directed (next : Next G T) (bnd : Bounded G H J L R' V)
    (table : Presentation A R' P D)
    (h : directed A R' D a b) {u v : Tick} (ha : change G J R' V a u)
    (hb : change G J R' V b v) : directed T V (inherited G J D) u v := by
  obtain ⟨e,he,x,hx,rfl,rfl⟩ := h
  have old := table.valid e he
  obtain ⟨z,hz,p,px,l⟩ := source_of_transfer next bnd old.hi ha
  obtain ⟨y,hy,q,qx,r⟩ := source_of_transfer next bnd old.lo hb
  have mem : ((e,z),y) ∈ triples G J D := ⟨he,hz,hy,p,q,x,⟨hx,px⟩,qx⟩
  exact ⟨_,Set.mem_image_of_mem (trim J) mem,x,⟨⟨hx,px⟩,qx⟩,l,r⟩

theorem pull_directed (next : Next G T) (R' : Ranges)
    (h : directed T V (inherited G J D) a b) :
    ∃ u v, change G J R' V u a ∧ change G J R' V v b ∧ directed A R' D u v := by
  obtain ⟨_,⟨⟨⟨e,z⟩,y⟩,⟨he,hz,hy,hp,hn,_⟩,rfl⟩,x,⟨⟨hx,px⟩,qx⟩,rfl,rfl⟩ := h
  exact ⟨_,_,transfer_at next hz px,transfer_at next hy qx,
    e,he,x,hx,congrArg (fun i => readAt A R' i x) hp,congrArg (fun i => readAt A R' i x) hn⟩

theorem inherited_graph (next : Next G T) (bnd : Bounded G H J L R' V)
    (table : Presentation A R' P D) (a b : Tick) :
    moved (change G J R' V) P a b ↔
      directed T V (inherited G J D) a b ∨ directed T V (inherited G J D) b a := by
  constructor
  · rintro ⟨x,y,f,g,p⟩
    exact ((table.graph _ _).mp p).imp
      (fun h => carried_directed next bnd table h f g)
      (fun h => carried_directed next bnd table h g f)
  · rintro (l|r)
    · obtain ⟨x,y,f,g,h⟩ := pull_directed next R' l
      exact ⟨x,y,f,g,(table.graph x y).mpr (Or.inl h)⟩
    · obtain ⟨x,y,f,g,h⟩ := pull_directed next R' r
      exact ⟨y,x,g,f,(table.graph y x).mpr (Or.inr h)⟩

end Lax610153Proofs
