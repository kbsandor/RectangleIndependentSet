import Lax610153Proofs.ArmSupport
import Lax610153Proofs.TwoExits

/-!
# At most two protruding arms

If a piece of an arm enters the interior and the whole arm is
not supported, one of its two banks must change group before the
end of the original arm. This uses an exit at a point of that arm.
Distinct original arms cannot be charged to the same exit.
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}
variable {C : Set Cell} {x t : ℝ}

theorem protrusion_exit (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ blocks F L (good B M E L F)) (hw : w ∈ E) (iw : w.tip.rod ∉ M)
    (bx : AtBase M w.tip.rod x) (touch : (arm w.tip x ∩ interior (area C)).Nonempty)
    (ns : ¬supported w.tip x (area C)) :
    ∃ z ∈ exits C L, corner z.1 z.2 ∈ arm w.tip x := by
  obtain ⟨_,⟨s,hs,rfl⟩,inside⟩ := touch
  have hi : w.tip.rod ∈ D \ M := ⟨in_plan c hw,iw⟩
  have hx := arm_base_inside c hw iw bx
  have sub := block_sub c hc
  let I := PathTo x (tipCoord w.tip) w.tip.high
  have interval : IsPreconnected I := by
    unfold I PathTo
    split
    · exact isPreconnected_Ioc
    · exact isPreconnected_Ico
  by_contra no
  apply ns
  apply banks_support c ne hc hw iw bx
  intro a
  let S (R : Cell) := {t : ℝ | BankTile R (along w.tip.rod.bar t) w.tip.rod.bar.vertical a}
  have cover : ∀ t ∈ I, ∃ Q ∈ F, t ∈ S Q :=
    fun t ht => route_cover c hw hx (arm_route w hx ht).1 a
  obtain ⟨U,hu,bank⟩ := cover s hs
  have uin : U ∈ C := area_incident c sub inside hu bank.1
  refine bank_connect interval S (fun _ _ => bank_closed _ _ _) cover C ?_ ⟨s,hs,U,hu,bank,uin⟩
  intro R hr Q hq t ht r q rc
  by_cases same : R = Q
  · exact same ▸ rc
  obtain ⟨⟨d,ed⟩,⟨e,ee⟩⟩ := bank_corners c hr hq same r q
  have hd := route_corner_mixed c hw hi hx bx (arm_route w hx ht).1 hr ed
  by_contra out
  refine no ⟨⟨R,d⟩,⟨⟨rc,hd⟩,?_⟩,t,ht,ed.symm⟩
  rintro ⟨T,tc,rt,f,ef⟩
  have eq := unique_other c hr hq (sub tc) hd same rt (ed.trans ee.symm) ef
  exact out (eq.symm ▸ tc)

theorem protrusion_bound (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ blocks F L (good B M E L F)) :
    (protrusions M E C).ncard ≤ 2 := by
  classical
  have sub := block_sub c hc
  rcases hc with ch | ⟨R,hr,rfl⟩
  · have ex : (exits C L).Finite :=
      ((F.finite_toSet.subset sub).prod (Set.finite_univ (α := Dir))).subset
        fun _ hz => ⟨hz.1.1,trivial⟩
    have charge : ∀ w ∈ protrusions M E C, ∃ z ∈ exits C L,
        ∃ x, AtBase M w.tip.rod x ∧ corner z.1 z.2 ∈ arm w.tip x := by
      rintro w ⟨hw,iw,x,bx,touch,ns⟩
      obtain ⟨z,hz,hit⟩ := protrusion_exit c ne (Or.inl ch) hw iw bx touch ns
      exact ⟨z,hz,x,bx,hit⟩
    let zero : Incidence := (B,false,false)
    let f (w : Stroke) := if h : w ∈ protrusions M E C then (charge w h).choose else zero
    have spec (w) (hw : w ∈ protrusions M E C) :
        f w ∈ exits C L ∧ ∃ x, AtBase M w.tip.rod x ∧ corner (f w).1 (f w).2 ∈ arm w.tip x := by
      simp only [f,dif_pos hw]
      exact (charge w hw).choose_spec
    have inj : Set.InjOn f (protrusions M E C) := by
      intro w hw v hv eq
      obtain ⟨x,bx,ax⟩ := (spec w hw).2
      obtain ⟨y,by',ay⟩ := (spec v hv).2
      rw [eq] at ax
      exact arm_unique c hw.1 hv.1 hw.2.1 hv.2.1 bx by' ax ay
    exact (Set.ncard_le_ncard_of_injOn f (fun w hw => (spec w hw).1) inj ex).trans
      (two_exits c (fun _ h => h.1) (fun _ h => good_two c ne h) ch)
  · have empty : protrusions M E {R} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨hw,_,x,bx,⟨p,⟨y,hy,rfl⟩,inside⟩,_⟩
      have base := along_mem.mp bx.1
      have hp : along w.tip.rod.bar y ∈ points w.tip.rod.bar := by
        rw [along_mem]
        cases hh : w.tip.high
        · simp [PathTo,tipCoord,hh] at hy
          exact ⟨hy.1,hy.2.le.trans base.2⟩
        · simp [PathTo,tipCoord,hh] at hy
          exact ⟨base.1.trans hy.1.le,hy.2⟩
      exact Set.disjoint_left.mp (singleton_clear ((c.tiles R).mp hr.1)) inside
        (Set.mem_iUnion₂.mpr ⟨_,in_plan c hw,hp⟩)
    simp [empty]

end Lax610153Proofs
