import Lax610153Proofs.MateEvents
import Lax610153Proofs.MateRefine
namespace Lax610153Proofs.MateRound
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Groups Lax610153.Predecessor Lax610153.Bands
open Lax610153.Versions (Record)
open Lax610153.Strips Lax610153.BandMaps Lax610153.Paths
open Lax610153.ItineraryWindows Lax610153.CyclicStrip Lax610153.StripFamily
open Lax610153.Returns Lax610153.ReturnBands
open scoped Classical
variable {B : Cell} {A : Source B} {m s z : ℕ} {r : Record A m s}
variable {P Q : Lax610153.Walks.System} {W : Set Strip} {D : Set Tick} {S : Strip}

variable {C : Strip → Cycle s} {J : Strip → Set (Set Tick)} {G : Set (Set Tick)}

def locked (W : Set Strip) (C : Strip → Cycle s) (x : Tick) :=
  ∃ S ∈ W, ∃ t ∈ (C S).base, x = S.route t S.len ∨ x = other t

def rest (Q : Lax610153.Walks.System) (W : Set Strip) (C : Strip → Cycle s) :=
  fun x y => Q x y ∧ ¬locked W C x ∧ ¬locked W C y

def tests (S : Strip) (C : Cycle s) (J : Set (Set Tick)) :=
  {L ∈ insert C.base (insert ((fun t => S.route t S.len) '' C.base) J) | L.Nonempty}

theorem test_chart (inside : D ⊆ states r) (til : Tiling D P W)
    (core : ∀ S ∈ W, Core S Q (C S) (J S)) :
    ∃ G, Split (states r) G ∧ G.ncard ≤ 24*(W.ncard*(2*s+6))+6*A.U.ncard ∧
    (∀ x y, constantOn G x y → ∀ S ∈ W, ∀ L ∈ tests S (C S) (J S),
      (x ∈ L ↔ y ∈ L) ∧ (other x ∈ L ↔ other y ∈ L)) := by
  have pieces (S : Strip) (hu : S ∈ W) :
      (tests S (C S) (J S)).Finite ∧ (tests S (C S) (J S)).ncard ≤ 2*s+6 ∧
      ∀ L ∈ tests S (C S) (J S), Band L ∧ L ⊆ states r := by
    have data := core S hu
    have p := til.valid _ hu
    have ssub : S.start ⊆ states r := by
      rw [← start_row p]
      exact (til.inside S hu 0 (Nat.zero_le _)).trans inside
    have fi := data.finite.insert ((fun t => S.route t S.len) '' (C S).base)
    refine ⟨(fi.insert _).sep _,(Set.ncard_le_ncard (Set.sep_subset _ _) (fi.insert _)).trans
      ((Set.ncard_insert_le _ _).trans ?_),?_⟩
    · have step := Set.ncard_insert_le ((fun t => S.route t S.len) '' (C S).base) (J S)
      have bound := data.count
      omega
    rintro L ⟨hL,ne⟩
    rcases hL with rfl|hL
    · exact ⟨(data.reg ne).band,data.sub.trans ssub⟩
    rcases hL with rfl|hj
    · have b := (data.reg (Set.image_nonempty.mp ne)).band
      obtain ⟨c,hc,read⟩ := p.transport _ le_rfl
      refine ⟨band_image b (fun x hx y hy => (p.interval _ le_rfl).fixed _
        ⟨x,data.sub hx,rfl⟩ _ ⟨y,data.sub hy,rfl⟩) hc (fun x hx => read _ (data.sub hx)),?_⟩
      exact (Set.image_mono data.sub).trans ((til.inside S hu _ le_rfl).trans inside)
    · exact ⟨(data.tests _ hj).1,(data.tests _ hj).2.trans ssub⟩
  let V := til.finite.toFinset
  let K := fun S => tests S (C S) (J S)
  let U := ⋃ S ∈ W, K S
  have uf : U.Finite := til.finite.biUnion (fun S h => (pieces S h).1)
  have cnt : U.ncard ≤ W.ncard * (2*s+6) := by
    have ic : U.ncard ≤ ∑ S ∈ V, (K S).ncard := by
      simpa only [V,til.finite.mem_toFinset] using til.finite.toFinset.set_ncard_biUnion_le K
    calc
      _ ≤ ∑ S ∈ V, (K S).ncard := ic
      _ ≤ ∑ _S ∈ V, (2*s+6) := Finset.sum_le_sum fun S h => (pieces S
        (til.finite.mem_toFinset.mp h)).2.1
      _ = W.ncard * (2*s+6) := by simp [V,← Set.ncard_eq_toFinset_card]
  have ok (I : Set Tick) (hi : I ∈ U) : Band I ∧ I ⊆ states r := by
    obtain ⟨S,h⟩ := Set.mem_iUnion.mp hi
    obtain ⟨hu,hI⟩ := Set.mem_iUnion.mp h
    exact (pieces S hu).2.2 I hI
  obtain ⟨G,split,count,stable⟩ := end_overlay r _ uf ok
  exact ⟨G,split,count.trans (Nat.add_le_add (Nat.mul_le_mul_left _ cnt) le_rfl),
    fun x y xy S hS L hL => stable x y xy L (Set.mem_iUnion₂.mpr ⟨S,hS,hL⟩)⟩

def steady (W : Set Strip) (C : Strip → Cycle s) (J : Strip → Set (Set Tick))
    (G : Set (Set Tick)) :=
  ∀ x y, constantOn G x y → ∀ S ∈ W, ∀ L ∈ tests S (C S) (J S),
    (x ∈ L ↔ y ∈ L) ∧ (other x ∈ L ↔ other y ∈ L)

theorem lock_step (st : steady W C J G) {x y : Tick} (xy : constantOn G x y) :
    (locked W C x → locked W C y) ∧ (locked W C (other x) → locked W C (other y)) := by
  constructor
  · rintro ⟨S,hS,t,ht,h|h⟩
    · let L := (fun t => S.route t S.len) '' (C S).base
      have hx : x ∈ L := ⟨t,ht,h.symm⟩
      obtain ⟨u,hu,eq⟩ := (st _ _ xy _ hS L ⟨Or.inr (Or.inl rfl),x,hx⟩).1.mp hx
      exact ⟨S,hS,u,hu,Or.inl eq.symm⟩
    · have hx : other x ∈ (C S).base := by rwa [h,other_other]
      have hy := (st _ _ xy _ hS _ ⟨Or.inl rfl,t,ht⟩).2.mp hx
      exact ⟨S,hS,other y,hy,Or.inr (other_other y).symm⟩
  · rintro ⟨S,hS,t,ht,h|h⟩
    · let L := (fun t => S.route t S.len) '' (C S).base
      have hx : other x ∈ L := ⟨t,ht,h.symm⟩
      obtain ⟨u,hu,eq⟩ := (st _ _ xy _ hS L ⟨Or.inr (Or.inl rfl),_,hx⟩).2.mp hx
      exact ⟨S,hS,u,hu,Or.inl eq.symm⟩
    · have xt := congrArg other h
      simp only [other_other] at xt
      have hx : x ∈ (C S).base := xt.symm ▸ ht
      have hy := (st _ _ xy _ hS _ ⟨Or.inl rfl,t,ht⟩).1.mp hx
      exact ⟨S,hS,y,hy,Or.inr rfl⟩

theorem rest_budget (st : steady W C J G) (split : Split (states r) G)
    (pair : Paired Q) (sub : ∀ a b, Q a b → r.P a b) (cost : domainCost Q z) :
    Paired (rest Q W C) ∧ domainCost (rest Q W C)
      (2*((24*(z+2*r.D.ncard)+6*A.U.ncard)+G.ncard)) := by
  obtain ⟨Y,chart,price⟩ := chart_by_cost r sub cost
  have reverse {x y : Tick} : constantOn G x y → constantOn G y x := by
    rintro ⟨I,hI,hx,hy⟩
    exact ⟨I,hI,hy,hx⟩
  have same (x y a b : Tick) (_ : Q x a) (_ : Q y b) (xy : constantOn G x y)
      (ab : constantOn G (other a) (other b)) :
      (¬locked W C x ∧ ¬locked W C a) ↔ (¬locked W C y ∧ ¬locked W C b) := by
    have ha := (lock_step st ab).2
    have hb := (lock_step st (reverse ab)).2
    simp only [other_other] at ha hb
    exact and_congr (not_congr ⟨(lock_step st xy).1,(lock_step st (reverse xy)).1⟩)
      (not_congr ⟨ha,hb⟩)
  obtain ⟨I,fin,count,bands,dom⟩ := decision_bands r pair sub chart split same
  exact ⟨pair_test pair (fun _ _ e => ⟨e.2,e.1⟩),I,fin,
    count.trans (Nat.mul_le_mul_left _ (Nat.add_le_add price le_rfl)),bands,dom⟩

end Lax610153Proofs.MateRound
