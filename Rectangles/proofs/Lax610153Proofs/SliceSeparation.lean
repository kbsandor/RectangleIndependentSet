import Lax610153.CycleDivision
import Lax610153Proofs.EdgesTransport

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Groups
open Lax610153.Predecessor Lax610153.Bands Lax610153.BandMaps Lax610153.ItineraryWindows
open Lax610153.Versions (Record base)
open Lax610153.CyclicStrip Lax610153.Availability Lax610153.ReturnBands Lax610153.Returns
open Lax610153.CycleRows Lax610153.PhaseCharts Lax610153.Traversals
open scoped Classical
variable {B : Cell} {A : Source B} {m s : ℕ}
open Lax610153.CycleDivision Lax610153.StripFamily Lax610153.Paths Lax610153.Copies
open Lax610153.Spines Lax610153.Combs Lax610153.Subdivision Lax610153.Refinement
open Lax610153.Transfer Lax610153.Update Lax610153.Versions Lax610153.StripBounds
open Lax610153.Strips Lax610153.WindowTests Lax610153.CycleOutput Lax610153.CycleCosts
open Lax610153.LocalStrips Lax610153.Deletions Lax610153.ReturnTests Lax610153.Required
variable {T : Source B} {r : Record A m s} {u : Record T m s} {M : Layer s}
variable {F E P : Lax610153.Walks.System} {D : Set (Slice s)} {z k n : ℕ}
variable {a b x y : Tick} {C : Cycle s} {p q : Slice s}
variable {L : Layout B} {G : Lax610153.Children.Family A L}
variable {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ} {v : Fin m}

theorem edges_weaken {I J : Set Tick} (sub : I ⊆ J)
    (e : edges C I a b) : edges C J a b := by
  have f {x y} : arc C I x y → arc C J x y := by
    rintro ⟨u,hu,i,hi,w,hw,rest⟩
    exact ⟨u,sub hu,i,hi,w,sub hw,rest⟩
  exact e.imp f f

theorem edge_position {I : Set Tick} (e : edges C I a b) : occupies C I a := by
  rcases e with ⟨x,hx,i,hi,_,_,_,_,_,rfl,_⟩ | ⟨_,_,_,_,x,hx,i,hi,_,_,rfl⟩
  · exact ⟨x,hx,i,hi,rfl⟩
  · exact ⟨x,hx,i,hi,rfl⟩

theorem slice_unique (ready : Ready r M z) (div : Division M.rings F D)
    (hp : p ∈ D) (hq : q ∈ D) (ha : occupies p.1 (part p.1 p.2) a)
    (hb : occupies q.1 (part q.1 q.2) b) (same : a.1 = b.1) : p = q := by
  rcases p with ⟨C,W⟩
  rcases q with ⟨C',W'⟩
  obtain ⟨x,hx,i,hi,ex⟩ := ha
  obtain ⟨y,hy,j,hj,ey⟩ := hb
  have eq : C = C' := ready.cycles.apart _ (div.parent _ hp) _ (div.parent _ hq) a
    ⟨x,hx.1,i,hi,ex⟩ ⟨y,hy.1,j,hj,ey.trans same.symm⟩
  subst C'
  have eqxy := ((ready.cycles.regular _ (div.parent _ hp)).unique i hi j hj x hx.1 y hy.1
    (ex.trans (same.trans ey.symm))).2
  subst y
  exact div.apart _ hp _ hq rfl (time x) hx.2 hy.2

theorem slice_away (ready : Ready r M z) (div : Division M.rings F D)
    (hp : p ∈ D) (ha : occupies p.1 (part p.1 p.2) a)
    (pb : M.path b y) (same : a.1 = b.1) : False := by
  obtain ⟨t,ht,i,hi,eq⟩ := ha
  exact ready.away _ _ pb ⟨_,div.parent _ hp,t,ht.1,i,hi,eq.trans same⟩

theorem active_pair (ready : Ready r M z) (div : Division M.rings F D) :
    Paired (active M F D) ∧ ∀ x y, active M F D x y → r.P x y := by
  have sub : ∀ x y, active M F D x y → r.P x y := by
    rintro x y (e | ⟨p,hp,e⟩)
    · exact ready.sub x y e
    · exact ready.cycles.sub _ (div.parent _ hp.1) x y (edges_weaken (fun _ h => h.1) e)
  refine ⟨⟨?_,⟨fun _ _ _ h g => r.pairs.matching.1 _ _ _ (sub _ _ h) (sub _ _ g),
    fun _ _ _ h g => r.pairs.matching.2 _ _ _ (sub _ _ h) (sub _ _ g)⟩,
    fun _ h => r.pairs.different _ (sub _ _ h)⟩,sub⟩
  rintro x y (e | ⟨p,hp,e⟩)
  · exact Or.inl (ready.paired.reverse _ _ e)
  · exact Or.inr ⟨p,hp,Or.symm e⟩

/-- Both copies of a saved position are unavailable for insertion. -/
theorem frozen_away (ready : Ready r M z) (div : Division M.rings F D)
    (pres : preservesPositions F) (dis : ∀ i j k, F i j → (E j k ∨ E k j) → False)
    (e : joined F (active M F D) E a b) : ¬onRing (frozen F D) a := by
  rintro ⟨_,⟨p,hp,rfl⟩,ha⟩
  obtain ⟨x,hx,fx⟩ := transport_position hp.2.2 ha
  rcases e with ⟨u,w,fu,_,e⟩ | fresh
  · have same := pres x a u a fx fu rfl
    rcases e with pu | ⟨q,hq,eq⟩
    · exact slice_away ready div hp.1 hx pu same
    · have key := slice_unique ready div hp.1 hq.1 hx (edge_position eq) same
      exact hq.2 (key ▸ hp.2)
  · exact dis x a b fx fresh

theorem protect_transfer (div : Division M.rings F D) (mf : PartialMatching F)
    (e : moved F (protectedPairs M) a b) :
    moved F (active M F D) a b ∨ ∃ C ∈ frozen F D, guard C a b := by
  obtain ⟨x,y,fx,fy,e⟩ := e
  rcases e with xy | ⟨C,hC,t,ht,edge⟩
  · exact Or.inl ⟨x,y,fx,fy,Or.inl xy⟩
  obtain ⟨W,hW,tw⟩ := div.cover C hC t ht
  by_cases h : saved F (C,W)
  · refine Or.inr ⟨transport C W F,⟨(C,W),⟨hW,h⟩,rfl⟩,?_⟩
    rw [guard_transport (div.whole _ hW) h.2 mf]
    exact ⟨x,y,fx,fy,t,tw,edge⟩
  · refine Or.inl ⟨x,y,fx,fy,Or.inr ⟨(C,W),⟨hW,h⟩,?_⟩⟩
    exact edges_weaken (fun _ hx => ⟨hx.1,(div.whole _ hW).2.2.2 t tw hx.2⟩) edge

end Lax610153Proofs
