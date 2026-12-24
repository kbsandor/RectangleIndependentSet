import Lax610153Proofs.SourceOverlay
import Lax610153Proofs.TimeMesh
import Lax610153Proofs.MissCount
import Lax610153Proofs.IndexedSum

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
open Lax610153.Subdivision

variable {B R : Cell} {A : Source B} {N : Layout B} {C K : Set Cell} {w u : Stroke} {x t : ℝ} {i j : Rod}
variable {s : Slot} {I : Set Slot} {Q : Set Cell} {m : Motion}

private theorem mesh_at (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M)
    {H : Entry × Entry → Set ℝ}
    (tr : Overlay A N H)
    {key : Stroke → Set Cell}
    (charge : ∀ K ∈ N.U, ∀ w ∈ carried N.M N.E K, oldMiss A N w → key w = K)
    (hk : K ∈ N.U) :
    ∃ I, Partition A N K I ∧
      I.ncard ≤ {z ∈ overlaps A.U A.P N.U N.P | z.2.1 = K}.ncard +
        2 * {w ∈ {w | oldMiss A N w} | key w = K}.ncard + 1 := by
  let Z := {z ∈ overlaps A.U A.P N.U N.P | z.2.1 = K}
  let R := {z ∈ Z | (H z).Nonempty}
  let T := {w ∈ {w | oldMiss A N w} | key w = K}
  let W := carried N.M N.E K
  let X := {w ∈ W | oldMiss A N w}
  let J (z : Entry × Entry) := reading N z.2 '' H z
  have fz : Z.Finite := tr.finite.sep _
  have ft : T.Finite := (drawn_info N.plan.done.1).1.subset fun _ h => h.1.1
  have fw : W.Finite := (drawn_info N.plan.done.1).1.subset fun _ h => h.1
  have fx : X.Finite := fw.sep _
  have span (z) (h : z ∈ R) : ∃ a b, a ≤ b ∧ J z = Set.Icc a b := by
    obtain ⟨_,_,_,_,_,empty | ⟨_,_,l,r,_,le,_,eq⟩⟩ := tr.maps z h.1.1
    · exact (h.2.ne_empty empty).elim
    exact ⟨l,r,le,eq⟩
  have dis (z) (hz : z ∈ R) (y) (hy : y ∈ R) (eq : z.2 = y.2) (ne : z ≠ y) :
      Disjoint (J z) (J y) := by
    have inj : Function.Injective (reading N z.2) :=
      ((N.timed.schedule _ hz.1.1.2.1.1).clocks _ hz.1.1.2.1.2).bij.1
    have iden := hz.1.1.2.2.1.trans ((congrArg physical eq).trans hy.1.1.2.2.1.symm)
    have sep := tr.disjoint z hz.1.1 y hy.1.1 iden ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,e⟩
    rw [← eq] at e
    exact Set.disjoint_left.mp sep ht (inj e ▸ hu)
  obtain ⟨I,fin,count,ord,sep,cover,event,single,isolate⟩ :=
    time_mesh (show R.Finite from fz.sep _) Prod.snd J span dis (fx.image (N.m K).time)
      (fw.image (N.m K).time) (Set.image_mono fun _ h => h.1) (N.valid K hk)
  have during {s : Slot} {i : Rod} {C : Set Cell} (h : fromPort A N K s i C) :
      ((C,i),(K,i)) ∈ R ∧ (J ((C,i),(K,i)) ∩ Set.Ioo s.1 s.2).Nonempty := by
    obtain ⟨hi,hc,w,hw,lab,old⟩ := h
    obtain ⟨mem,site⟩ := past_site keep marks hc hk hi hw.1 lab old
    have hH := (tr.hull _ mem).1.1 site
    exact ⟨⟨⟨mem,rfl⟩,_,hH⟩,_,⟨_,hH,(N.timed.schedule _ hk).reads w hw.1 i hi lab⟩,hw.2⟩
  refine ⟨I,⟨fin,ord,sep,cover.trans (N.region K hk),?_,?_,?_⟩,?_⟩
  · intro w hw
    obtain ⟨s,hs,mem⟩ := event _ ⟨w,hw,rfl⟩
    exact ⟨s,hs,hw,mem⟩
  · intro s hs i C Q p q
    obtain ⟨a,b⟩ := during p
    obtain ⟨d,e⟩ := during q
    exact congrArg (fun z : Entry × Entry => z.1.1) (single s hs _ a _ d rfl b e)
  · intro s hs w hw old v hv
    exact (N.timed.schedule K hk).distinct hw.1 hv.1
      (isolate s hs _ ⟨w,⟨hw.1,old⟩,rfl⟩ hw.2 _ ⟨v,hv.1,rfl⟩ hv.2)
  · have a := Set.ncard_le_ncard (show R ⊆ Z from fun _ h => h.1) fz
    have b := (Set.ncard_image_le (f := (N.m K).time) fx).trans
      (Set.ncard_le_ncard (show X ⊆ T from fun w h => ⟨h.2,charge K hk w h.1 h.2⟩) ft)
    exact count.trans (Nat.add_le_add_right (Nat.add_le_add a (Nat.mul_le_mul_left 2 b)) _)

/-- One cut after each live run and at most two per formerly missed arm. -/
theorem time_partition (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M) :
    ∃ I : Set Cell → Set Slot, (∀ K ∈ N.U, Partition A N K (I K)) ∧
      let Y := {z : Set Cell × Slot | z.1 ∈ N.U ∧ z.2 ∈ I z.1}
      Y.Finite ∧ Y.ncard ≤ 2 * (A.U.ncard + (missed A.M A.E A.U).ncard) + 3 * N.U.ncard := by
  obtain ⟨H,tr⟩ := source_overlay A N
  obtain ⟨key,fin,bound,charge⟩ := miss_count A N
  choose! I pi count using fun K hk => mesh_at keep marks tr charge (K := K) hk
  obtain ⟨yf,yn⟩ := indexed_total N.til.tiling.finite tr.finite fin
    (fun z => z.2.1) key I (fun K hk => ⟨(pi K hk).finite,count K hk⟩)
  refine ⟨I,pi,yf,yn.trans ?_⟩
  have := tr.count
  omega

end Lax610153Proofs
