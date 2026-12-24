import Lax610153.Provisional
import Lax610153Proofs.BentTime
import Lax610153Proofs.StraightChain
import Lax610153Proofs.ParallelTime
import Lax610153Proofs.MovingSmall

/-!
# Assemble provisional sweeps of every panel
-/
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Shapes Lax610153.ChainShapes
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}
variable {C : Set Cell} {x t : ℝ}
variable {o l r : Point} {a : Dir} {v : Bool}
open Lax610153.Sweeps Lax610153.Schedules Lax610153.Transfer
variable {u : Stroke} {f : ℝ ≃o ℝ}
open Lax610153.Pieces
open Lax610153.Copies Lax610153.Provisional
variable {U : Set (Set Cell)} {P : Set Cell → Set Rod}

private theorem restrict_clock {I J : Set Rod} {time : Stroke → ℝ} {read : Rod → ℝ → ℝ}
    {cuts : ℝ → Region} (sub : I ⊆ J) (h : Schedule M E C J time read cuts) :
    Schedule M E C I time read cuts :=
  ⟨fun i hi => h.clocks i (sub hi),h.distinct,h.interior,h.at_event,
    fun w hw i hi => h.reads w hw i (sub hi)⟩

theorem sweep_chain (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) :
    ∃ time read cuts, Schedule M E C (ports C M) time read cuts ∧
      (∀ t, small (cuts t)) ∧ Realizes M E C L time read cuts := by
  obtain ⟨R,hr⟩ := (grouped_tiling c).nonempty C (Or.inl hc)
  by_cases both : ∀ v, HasAxis M (labelsOf (L R)) v
  · obtain ⟨o,a,l,r,axes,shape⟩ := bent_chain c ne hc hr both
    obtain ⟨f,affine,pieces,pass,distinct⟩ := provisional_order c ne hc hr axes shape
    have pos := bent_positive c ne hc hr both axes shape
    exact ⟨_,_,_,bent_schedule c ne hc hr axes shape affine pass distinct,
      moving_small shape.positive shape.proper.le o a f, Or.inr (Or.inr
      ⟨o,a,l,r,f,shape,pos.1,pos.2,fun Q hq v x => by
        rw [← at_label_pair c ne hc hr hq]
        exact axes v x,affine,pieces,pass,rfl,rfl,rfl⟩)⟩
  · push Not at both
    obtain ⟨v,no⟩ := both
    have miss : ¬HasAxis M (labelsOf (L R)) (!(!v)) := by simpa using no
    obtain ⟨l,r,b,t,shape⟩ := straight_chain c ne hc hr miss
    exact ⟨_,_,_,parallel_schedule c ne hc hr miss shape,cross_small _ shape.width,
      Or.inr (Or.inl ⟨_,_,_,_,_,shape,rfl,rfl,rfl⟩)⟩

private theorem sweep_aside (c : Plan B D M E F L) (hr : R ∈ F) (J : Set Rod) :
    ∃ time read cuts, Schedule M E {R} J time read cuts ∧
      (∀ t, small (cuts t)) ∧ Realizes M E {R} L time read cuts := by
  have tile := (c.tiles R).mp hr
  have empty : carried M E {R} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro w ⟨hw,iw,x,bx,held⟩
    exact Set.disjoint_left.mp (singleton_clear tile)
      (held.1 (tip_in_arm _ (arm_base_inside c hw iw bx)))
      (Set.mem_iUnion₂.mpr ⟨_,in_plan c hw,ray_origin _⟩)
  have hyp (w : Stroke) (hw : w ∈ carried M E {R}) : False := (Set.eq_empty_iff_forall_notMem.mp empty) w hw
  refine ⟨fun _ => 0,fun _ => id,crossCut true R.x.lo R.x.hi R.y.lo R.y.hi,
    ⟨fun _ _ => id_clock, fun _ h => (hyp _ h).elim,?_,?_,fun w h => (hyp w h).elim⟩,
    cross_small _ tile.size.1, Or.inl ⟨R,rfl,empty,rfl⟩⟩
  · intro t z h
    have eq : area {R} = slab true R.x.lo R.x.hi R.y.lo R.y.hi := by
      change area {R} = boxSet R
      simp [area]
    rw [eq,interior_slab]
    exact ⟨h.1,h.2.1.symm ▸ h.2.2⟩
  · intro w hw iw x bx held
    exact (hyp w ⟨hw,iw,x,bx,held⟩).elim

theorem provisional_panels (c : Plan B D M E F L) (ne : M.Nonempty) :
    ∃ U P times read cuts, PanelTiling B D M E F U P ∧ Timed M E U P times read cuts ∧
      ∀ C ∈ U, Realizes M E C L (times C) (fun i => read (C,i)) (cuts C) := by
  classical
  let U := blocks F L (good B M E L F)
  obtain ⟨P,til⟩ := assemble_panels c ne
  have each (C : Set Cell) (hc : C ∈ U) :
      ∃ time read cuts, Schedule M E C (P C) time read cuts ∧
        (∀ t, small (cuts t)) ∧ Realizes M E C L time read cuts := by
    rcases hc with ch | ⟨R,hr,rfl⟩
    · obtain ⟨time,read,cuts,sch,small',exact'⟩ := sweep_chain c ne ch
      have sub : P C ⊆ ports C M := by
        intro i hi
        obtain ⟨hm,⟨l,r,lt,eq⟩,_⟩ := til.portData C (Or.inl ch) i hi
        exact ⟨hm,l,by rw [eq]; exact ⟨le_rfl,lt.le⟩⟩
      exact ⟨time,read,cuts,restrict_clock sub sch,small',exact'⟩
    · exact sweep_aside c hr.1 (P _)
  choose! times read cuts H using each
  exact ⟨U,P,times,(fun z => read z.1 z.2),cuts,til,
    ⟨fun C hc => (H C hc).1,fun C hc => (H C hc).2.1⟩,fun C hc => (H C hc).2.2⟩

end Lax610153Proofs
