import Lax610153Proofs.MateTests
import Lax610153Proofs.MateRings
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
open MateTiling MateRestrict

theorem ring_coord (til : Tiling D P W) (core : ∀ S ∈ W, Core S Q (C S) (J S))
    (hu : S ∈ W) {x a : Tick} (hx : x ∈ S.start) {i : ℕ} (hi : i ≤ S.len)
    (eq : a.1 = (S.route x i).1) : onRing (stored W C) a ↔ x ∈ (C S).base := by
  constructor
  · rintro ⟨c,⟨T,⟨hT,_⟩,rfl⟩,y,hy,j,hj,pos⟩
    have t := core T hT
    rw [t.len] at hj
    rw [t.rows] at pos
    obtain ⟨rfl,_,rfl⟩ := coord_eq til hu hT hx (t.sub hy) hi (Nat.le_of_lt_succ hj)
      (eq.symm.trans pos.symm)
    exact hy
  · intro yes
    exact ⟨C S,⟨S,⟨hu,x,yes⟩,rfl⟩,x,yes,i,by rw [(core S hu).len]; omega,
      by rw [(core S hu).rows]; exact eq.symm⟩

theorem free_rest (til : Tiling D P W) (core : ∀ S ∈ W, Core S Q (C S) (J S))
    (pair : Paired P) (free : ∀ x y, Q x y → x ∈ endDomain D P) :
    ∀ x y, rest Q W C x y → x ∈ endDomain (D \ {t | onRing (stored W C) t})
      (keep P {t | onRing (stored W C) t}) := by
  intro x y h
  have enabled := free _ _ h.1
  refine ⟨⟨enabled.1,?_⟩,fun z e => enabled.2 z e.1⟩
  intro on
  obtain ⟨u,hu,t,ht,side,rfl⟩ := endpoint_of_stop til pair enabled
  apply h.2.1
  cases side
  · have atCore := (ring_coord til core hu ht (Nat.zero_le _) (a := endpoint u t false) rfl).mp on
    exact ⟨u,hu,t,atCore,Or.inr (by simp [endpoint,(til.valid u hu).beginAt t ht])⟩
  · have atCore := (ring_coord til core hu ht le_rfl (a := endpoint u t true) rfl).mp on
    exact ⟨u,hu,t,atCore,Or.inl rfl⟩

theorem locked_event (core : ∀ S ∈ W, Core S Q (C S) (J S))
    (pair : Paired Q) {a b : Tick} (e : Q a b) (touch : locked W C a) :
    ∃ S ∈ W, ∃ x y, event S Q a b x y ∧ (x ∈ (C S).base ∨ y ∈ (C S).base) := by
  obtain ⟨S,hu,t,ht,l|l⟩ := touch
  · obtain ⟨v,hv,q⟩ := (core _ hu).outgoing t ht
    have by' := pair.matching.1 _ _ _ (l ▸ e) q
    exact ⟨S,hu,t,v,⟨⟨(core _ hu).sub ht,hv,q⟩,Or.inl ⟨l,by'⟩⟩,Or.inl ht⟩
  · obtain ⟨u,hx,q⟩ := (core _ hu).incoming t ht
    have bx := pair.matching.1 _ _ _ (l ▸ e) (pair.reverse _ _ q)
    exact ⟨S,hu,u,t,⟨⟨hx,(core _ hu).sub ht,q⟩,Or.inr ⟨bx,l⟩⟩,Or.inr ht⟩

theorem guard_or_rest (core : ∀ S ∈ W, Core S Q (C S) (J S))
    (pair : Paired Q) {a b : Tick} (e : Q a b)
    (save : ∀ S ∈ W, ∀ x y, event S Q a b x y → saved S (C S) x y) :
    (∃ c ∈ stored W C, guard c a b) ∨ rest Q W C a b := by
  by_cases left : ¬locked W C a ∧ ¬locked W C b
  · exact Or.inr ⟨e,left⟩
  left
  have some : ∃ S ∈ W, ∃ x y, event S Q a b x y ∧ (x ∈ (C S).base ∨ y ∈ (C S).base) := by
    by_cases yes : locked W C a
    · exact locked_event core pair e yes
    obtain ⟨S,hu,x,y,⟨ret,h⟩,touch⟩ := locked_event core pair (pair.reverse _ _ e)
      (by by_contra no; exact left ⟨yes,no⟩)
    exact ⟨S,hu,x,y,⟨ret,h.symm⟩,touch⟩
  obtain ⟨S,hu,x,y,h,touch⟩ := some
  have ne : (C S).base.Nonempty := touch.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  refine ⟨C S,⟨S,⟨hu,ne⟩,rfl⟩,?_⟩
  have g := (save S hu x y h).resolve_left (fun no => touch.elim no.1 no.2)
  rcases h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g
  · obtain ⟨z,hz,edge⟩ := g
    exact ⟨z,hz,edge.symm⟩

def refines (W W' : Set Strip) (G : Set (Set Tick)) :=
  ∀ u ∈ W', ∃ S ∈ W, u.route = S.route ∧ u.len = S.len ∧ u.start ⊆ S.start ∧
    ∀ x ∈ u.start, ∀ y ∈ u.start, constantOn G x y

theorem core_refine (til : Tiling D P W) (inside : D ⊆ states r) (split : Split (states r) G) :
    ∃ W', Tiling D P W' ∧ W'.ncard ≤ W.ncard + 2*G.ncard ∧ refines W W' G := by
  obtain ⟨W',ok,size,property⟩ := MateRefine.refine_strip_ends til inside split
  refine ⟨W',ok,size,?_⟩
  intro u hu
  obtain ⟨S,hS,q,l,sub,⟨I,hi,band⟩,_⟩ := property u hu
  rw [start_row (ok.valid _ hu)] at band
  exact ⟨S,hS,q,l,sub,fun _ hx _ hy => ⟨I,hi,band hx,band hy⟩⟩

theorem uniform_core (til : Tiling D P W) (core : ∀ S ∈ W, Core S Q (C S) (J S))
    (st : steady W C J G) {W' : Set Strip} (ref : refines W W' G) :
    ∀ u ∈ W', ∀ x ∈ u.start, ∀ y ∈ u.start, ∀ i ≤ u.len, ∀ j ≤ u.len,
      onRing (stored W C) (u.route x i) ↔ onRing (stored W C) (u.route y j) := by
  intro u hu x hx y hy i hi j hj
  obtain ⟨S,hS,q,l,sub,g⟩ := ref u hu
  rw [q]
  rw [l] at hi hj
  rw [ring_coord til core hS (sub hx) hi rfl,ring_coord til core hS (sub hy) hj rfl]
  by_cases ne : (C S).base.Nonempty
  · exact (st _ _ (g _ hx _ hy) S hS _ ⟨Or.inl rfl,ne⟩).1
  · simp [Set.not_nonempty_iff_eq_empty.mp ne]

theorem rest_separated (core : ∀ S ∈ W, Core S Q (C S) (J S))
    (st : steady W C J G) {W' : Set Strip} (ref : refines W W' G)
    {M : Set Tick} {R : Lax610153.Walks.System} (til : Tiling M R W') (pair : Paired R)
    (pending : Paired (rest Q W C)) (sub : ∀ a b, Q a b → r.P a b)
    (free : ∀ a b, rest Q W C a b → a ∈ endDomain M R) :
    ∀ a b, rest Q W C a b → separated W' a b := by
  have forward (u : Strip) (hu : u ∈ W') (x : Tick) (hx : x ∈ u.start)
      (y : Tick) (hy : y ∈ u.start) :
      ¬rest Q W C (endpoint u x true) (endpoint u y false) := by
    intro edge
    obtain ⟨S,hS,q,l,inc,g⟩ := ref u hu
    simp only [endpoint,Bool.false_eq_true,↓reduceIte,(til.valid u hu).beginAt y hy,q,l] at edge
    have ret : returnsTo S Q x y := ⟨inc hx,inc hy,edge.1⟩
    obtain ⟨K,hk,xk,yk⟩ := (core S hS).fringe x y ret
      (fun hit => edge.2.1 ⟨S,hS,x,hit,Or.inl rfl⟩)
    exact yk ((st _ _ (g x hx y hy) _ hS K ⟨Or.inr (Or.inr hk),x,xk⟩).1.mp xk)
  intro a b e
  obtain ⟨u,hu,x,hx,i,rfl⟩ := endpoint_of_stop til pair (free _ _ e)
  obtain ⟨v,hv,y,hy,j,rfl⟩ := endpoint_of_stop til pair (free _ _ (pending.reverse _ _ e))
  refine ⟨u,hu,v,hv,?_,i,j,⟨x,hx,rfl⟩,y,hy,rfl⟩
  rintro rfl
  have diff := arc_separate r _ _ (sub _ _ e.1)
  cases i <;> cases j
  · exact diff ((endpoint_map (til.valid _ hu) false).fixed _ hx _ hy)
  · exact forward _ hu y hy x hx (pending.reverse _ _ e)
  · exact forward _ hu x hx y hy e
  · exact diff ((endpoint_map (til.valid _ hu) true).fixed _ hx _ hy)

end Lax610153Proofs.MateRound
