import Lax610153Proofs.EntryBounds
import Lax610153Proofs.SharedOverlay
import Lax610153Proofs.ArmBank

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}
variable {C : Set Cell} {x t : ℝ}

open Lax610153.Transfer
variable {D' M' : Set Rod} {E' : Set Stroke} {F' : Finset Cell} {L' : Cell → Labels}
variable {U V : Set (Set Cell)} {P P' : Set Cell → Set Rod} {K : Set Cell}

private theorem entry_open_interval (til : PanelTiling B D M E F U P)
    (z : Entry) (hz : z ∈ entries U P) :
    ∃ l r, l < r ∧ interior (port z.1 z.2) = Set.Ioo l r := by
  obtain ⟨l,r,h,eq⟩ := (til.portData z.1 hz.1 z.2 hz.2).2.1
  exact ⟨l,r,h,by rw [eq,interior_Icc]⟩

/-- Count matching pairs of ports, separately on each physical spine side. -/
theorem overlay_count (old : PanelTiling B D M E F U P) (newer : PanelTiling B D' M' E' F' V P') :
    (overlaps U P V P').ncard ≤ 2 * U.ncard + 2 * V.ncard := by
  obtain ⟨a,ha⟩ := entries_bound old
  obtain ⟨b,hb⟩ := entries_bound newer
  let intervals (z : Entry) := interior (port z.1 z.2)
  exact (keyed_overlay a b intervals intervals physical physical (entry_open_interval old)
    (entry_open_interval newer) (entries_apart old) (entries_apart newer)).trans (Nat.add_le_add ha hb)

/-- A tooth surviving the restart cannot turn into a marked spine.
The two support witnesses yield a counted overlap containing its base,
even if the two extensions have different lengths. -/
theorem continuing_overlap (c : Plan B D M E F L) (c' : Plan B D' M' E' F' L')
    (old : PanelTiling B D M E F U P) (newer : PanelTiling B D' M' E' F' V P')
    (keep : D ⊆ D') (marks : M ⊆ M') (hw : w ∈ E) (iw : w.tip.rod ∉ M)
    (bx : AtBase M w.tip.rod x) (hc : C ∈ U) (hk : K ∈ V)
    (h : supported w.tip x (area C)) (h' : supported w.tip x (area K)) :
    ∃ z ∈ overlaps U P V P', z.1.1 = C ∧ z.2.1 = K ∧
      w.tip.rod.bar.level ∈ sites M E z := by
  obtain ⟨i,hi,lab,base,key⟩ := support_physical c old hw iw bx hc h
  have im := (old.portData C hc i hi).1
  have iw' : w.tip.rod ∉ M' := fun hw' => iw (c'.spines.labels (marks im) hw' lab ▸ im)
  have bx' : AtBase M' w.tip.rod x := by
    obtain ⟨a,j,hj,e,b⟩ := bx
    exact ⟨a,j,marks hj,e,b⟩
  have mem : w.tip ∈ Stroke.tip '' E' := by
    rw [c'.done.2]
    exact keep (in_plan c hw)
  obtain ⟨v,hv,tip⟩ := mem
  rw [← tip] at iw' bx' h'
  obtain ⟨j,hj,lab',base',key'⟩ := support_physical c' newer hv iw' bx' hk h'
  rw [tip] at lab' base' key'
  have eq := c'.spines.labels (marks im) (newer.portData K hk j hj).1 (lab.trans lab'.symm)
  subst j
  exact ⟨((C,i),(K,i)), ⟨⟨hc,hi⟩,⟨hk,hj⟩,key.trans key'.symm,_,base,base'⟩,rfl,rfl,
    ⟨base,base'⟩,w,hw,iw,rfl,lab,key,x,bx,h,by rw [tip] at h'; exact h'⟩

end Lax610153Proofs
