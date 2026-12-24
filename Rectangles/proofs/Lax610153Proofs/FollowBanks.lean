import Lax610153.Fragments
import Lax610153Proofs.Route
import Lax610153Proofs.RouteCross
import Lax610153Proofs.GroupGeometry
import Lax610153Proofs.BankCover
import Lax610153Proofs.BankConnect
import Lax610153Proofs.TouchCorner

/-!
# Following the two sides of a tooth

Each bank is covered by a finite family of closed intervals. Distinct
tiles meeting on one bank have a common mixed corner. If none of the
supporting tiles is set aside, the two banks are joined at the far stop.
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}
variable {C : Set Cell} {x t : ℝ}

variable {a : Bool}

theorem at_stop_bank (c : Plan B D M E F L) (hr : R ∈ F)
    (eq : corner R (atStop w a) = stopAt w) :
    BankTile R (stopAt w) w.tip.rod.bar.vertical a := by
  have b := corner_bank ((c.tiles R).mp hr).size (atStop w a) w.tip.rod.bar.vertical
  rw [eq,stop_sign] at b
  exact b

theorem route_cover (c : Plan B D M E F L) (hw : w ∈ E)
    (hx : x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi)
    (ht : t ∈ route w x) (a : Bool) :
    ∃ R ∈ F, BankTile R (along w.tip.rod.bar t) w.tip.rod.bar.vertical a := by
  by_cases last : t = position w.tip w.len
  · subst t
    obtain ⟨R,⟨hr,eq⟩,_⟩ := incident_stop c hw a
    exact ⟨R,hr,at_stop_bank c hr eq⟩
  obtain ⟨inside,both⟩ := route_body c.diagram c.done.1 hw hx ht last
  obtain ⟨R,tr,b⟩ := bank_cover (extended_tiling c.size c.diagram c.done) inside both a
  exact ⟨R,(c.tiles R).mpr tr,b⟩

theorem follow_banks (c : Plan B D M E F L) (hw : w ∈ E)
    (hi : w.tip.rod ∈ D \ M) (hx : x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi)
    (bx : AtBase M w.tip.rod x)
    (clean : w.tip.rod ∉ affected D M ((F : Set Cell) \ good B M E L F)) :
    ∃ C ∈ chains (good B M E L F) (Join L), ∀ a, ∀ t ∈ route w x,
      ∀ R ∈ F, BankTile R (along w.tip.rod.bar t) w.tip.rod.bar.vertical a → R ∈ C := by
  let G := good B M E L F
  have reg {R : Cell} {t : ℝ} {a : Bool} (hr : R ∈ F)
      (b : BankTile R (along w.tip.rod.bar t) w.tip.rod.bar.vertical a) : R ∈ G := by
    by_contra bad
    exact clean ⟨hi,R,⟨hr,bad⟩,bank_faces (i := w.tip.rod) b⟩
  obtain ⟨f,_,mem,_⟩ := stop_pair c hw
  have atEnd (a : Bool) := at_stop_bank c (mem a).1 (mem a).2
  have fg (a : Bool) : f a ∈ G := reg (mem a).1 (atEnd a)
  let C := chain G (Join L) (f false)
  have hc : C ∈ chains G (Join L) := ⟨f false,fg false,rfl⟩
  have mark (a : Bool) : MixedAt (L (f a)) (atStop w a) :=
    (corner_mixed_iff c (mem a).1 _).mpr ⟨w,hw,(mem a).2.symm⟩
  have start (a : Bool) : f a ∈ C := by
    have initial : f false ∈ C := chain_self (fg false)
    by_cases same : f false = f a
    · exact same ▸ initial
    exact chain_closed hc initial (fg a) ⟨same,_,_,mark false,mark a,
      (mem false).2.trans (mem a).2.symm⟩
  refine ⟨C,hc,?_⟩
  intro a
  let S (R : Cell) := {t : ℝ | BankTile R (along w.tip.rod.bar t) w.tip.rod.bar.vertical a}
  refine bank_connect (route_connected w x) (F := F) S (fun _ _ => bank_closed _ _ _)
    (fun _ ht => route_cover c hw hx ht a) C ?_
    ⟨_,route_end w hx,f a,(mem a).1,atEnd a,start a⟩
  intro R hr Q hq t ht r q rc
  by_cases same : R = Q
  · exact same ▸ rc
  obtain ⟨⟨d,ed⟩,⟨e,ee⟩⟩ := bank_corners c hr hq same r q
  have hd := route_corner_mixed c hw hi hx bx ht hr ed
  have he := route_corner_mixed c hw hi hx bx ht hq ee
  exact chain_closed hc rc (reg hq q) ⟨same,d,e,hd,he,ed.trans ee.symm⟩

end Lax610153Proofs
