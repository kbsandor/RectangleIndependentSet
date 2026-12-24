import Lax610153Proofs.Quadrant
import Lax610153Proofs.ChartMotion

/-!
# Direction of a chain through a mixed contact
The two sectors differ in precisely one sign. In fixed reflected
coordinates this changes the parity test for the start of a strip.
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

theorem opposite_tags (c : Plan B D M E F L) (hr : R ∈ F) (hq : Q ∈ F) (n : R ≠ Q)
    (hd : MixedAt (L R) d) (eq : corner R d = corner Q e) (a : Dir) :
    insideDir a d ↔ ¬insideDir a e := by
  obtain ⟨w,hw,hit⟩ := (corner_mixed_iff c hr d).mp hd
  obtain ⟨f,_,_,cover⟩ := stop_pair c hw
  obtain ⟨b,fb,rfl⟩ := cover R hr d hit.symm
  obtain ⟨j,fj,rfl⟩ := cover Q hq e (hit.trans eq).symm
  have diff : b ≠ j := fun h => n (fb.symm.trans ((congrArg f h).trans fj))
  have flip : ∀ (a : Dir) (b j h : Bool), b ≠ j →
      (insideDir a (b,h) ↔ ¬ insideDir a (j,h)) ∧
      (insideDir a (h,b) ↔ ¬ insideDir a (h,j)) := by
    unfold insideDir
    decide
  cases hv : w.tip.rod.bar.vertical <;> simp only [atStop,hv,if_true,if_false,Bool.false_eq_true]
  · exact (flip a b j _ diff).2
  · exact (flip a b j _ diff).1

theorem chain_connected_link {G U : Set Cell} (hc : C ∈ chains G (Join L))
    (sub : U ⊆ C) (any : U.Nonempty) (proper : U ≠ C) :
    ∃ R ∈ U, ∃ Q ∈ C, Q ∉ U ∧ Join L R Q := by
  by_contra! none
  obtain ⟨R,hr⟩ := any
  have hrc := sub hr
  have closed (X : Cell) (hx : X ∈ C) (u : X ∈ U) (Y : Cell) (hy : Y ∈ G)
      (j : Join L X Y) : Y ∈ U := by
    by_contra ny
    exact none X u Y (chain_closed hc hx hy j) ny j
  apply proper
  refine Set.Subset.antisymm sub ?_
  obtain ⟨Z,hz,rfl⟩ := hc
  let : Std.Symm (fun i j => i ∈ G ∧ j ∈ G ∧ Join L i j) :=
    ⟨fun _ _ h => ⟨h.2.1,h.1,join_symmetric L h.2.2⟩⟩
  intro Q hq
  have path := (symm hrc.2).trans hq.2
  clear hq
  induction path with
  | refl => exact hr
  | @tail X Y prior step ih =>
    exact closed X ⟨step.1,hrc.2.trans prior⟩ ih Y step.2.1 step.2.2

theorem chain_invariant {G : Set Cell} {α : Type} (hc : C ∈ chains G (Join L))
    (f : Cell → α) (hr : R ∈ C)
    (agree : ∀ i ∈ C, ∀ j ∈ C, Join L i j → f i = f j) :
    ∀ Q ∈ C, f Q = f R := by
  let U := {i ∈ C | f i = f R}
  have sub : U ⊆ C := fun _ h => h.1
  have all : U = C := by
    by_contra ne
    obtain ⟨i,hi,j,hj,no,link⟩ := chain_connected_link hc sub ⟨R,hr,rfl⟩ ne
    exact no ⟨hj,(agree i hi.1 j hj link).symm.trans hi.2⟩
  exact fun Q hq => (show Q ∈ U from all.symm ▸ hq).2

theorem chart_inj (o : Point) (a : Dir) : Function.Injective (chart o a) := by
  obtain ⟨f,eq⟩ := chart_homeo o a
  rw [← funext eq]
  exact f.injective

theorem endpoints_injective (c : Plan B D M E F L) (sub : C ⊆ (F : Set Cell))
    (I : Cell → Dir) (tag : Prop) (a : Dir) (o : Point)
    (mix : ∀ Q ∈ C, MixedAt (L Q) (I Q)) (kind : ∀ Q ∈ C, insideDir a (I Q) ↔ tag) :
    Set.InjOn (fun Q => chart o a (corner Q (I Q))) C := by
  intro X hx Y hy eq
  by_contra n
  have h := opposite_tags c (sub hx) (sub hy) n (mix X hx) (chart_inj _ _ eq) a
  rw [kind X hx,kind Y hy] at h
  exact iff_not_self h

end Lax610153Proofs
