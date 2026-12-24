import Lax610153Proofs.MateDomain
import Lax610153Proofs.MateJoin
import Lax610153Proofs.MateTarget
import Lax610153Proofs.MatePrice
import Lax610153Proofs.StripDomain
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

open MateWalk MateTiling MateRestrict
open Lax610153.Extensions Lax610153.RandomMate Lax610153.MixedCost
open Lax610153.Versions (base)
variable {P₀ Q₀ E : Lax610153.Walks.System} {k d t b : ℕ}
variable {V : Finset Rod} {a b' : Rod → Tick}

/-- State after d rounds. Only the still active domain needs to be tiled. -/
structure Stage (r : Record A m s) (P₀ Q₀ E : Lax610153.Walks.System) (k : ℕ)
    (V : Finset Rod) (a b : Rod → Tick) (d : ℕ) where
  D : Set Tick
  P : Lax610153.Walks.System
  Q : Lax610153.Walks.System
  W : Set Strip
  Z : Set (Cycle s)
  pending : Finset Rod
  dropped : Finset Rod
  z : ℕ
  til : Tiling D P W
  sub : D ⊆ states r
  flip : ∀ x ∈ D, other x ∈ D
  pair : Paired P
  pairQ : Paired Q
  dom : ∀ x y, P x y → x ∈ D
  free : ∀ x y, Q x y → x ∈ endDomain D P
  old : ∀ x y, P x y → join P₀ Q₀ x y
  fresh : ∀ x y, Q x y → Q₀ x y
  shortP : short P ((k+1)*2^d-1)
  steps : atMost P E (2^d-1)
  cost : domainCost Q z
  rings : Rings r Z
  apart : ∀ x ∈ D, ¬onRing Z x
  support : ∀ x, onRing Z x → ∃ i j, join P₀ Q₀ i j ∧ i.1 = x.1
  arcs : ∀ c ∈ Z, ∀ x y, edges c c.base x y → join P₀ Q₀ x y
  cyclic : ∀ c ∈ Z, ∀ n w, n ≤ s*c.len → follows (edges c c.base) n w →
    (indices E w n).card ≤ s*(2*2^d+1)
  carry : ∀ x y, P₀ x y → protectedPairs ⟨P,Z⟩ x y
  pend : pending ⊆ V
  loss : dropped ⊆ V
  count : s*dropped.card ≤ d*V.card
  current : ∀ i ∈ pending, Q (a i) (b i)
  kept : ∀ i ∈ V, i ∉ dropped → i ∉ pending → protectedPairs ⟨P,Z⟩ (a i) (b i)

noncomputable def mass (H : Stage r P₀ Q₀ E k V a b' d) :=
  H.W.ncard + H.z + H.Z.ncard + r.D.ncard + A.U.ncard

def growth (s : ℕ) := 1000000000000*(s+1)

theorem price_round {w z c l u y v g w' t' z' r' n : ℕ}
    (chart : y ≤ 24*(z+2*l)+6*u) (ref : v ≤ w+2*y)
    (test : g ≤ 24*(v*(2*s+6))+6*u) (ref' : w' ≤ v+2*g)
    (cost : t' ≤ 2*((24*(z+2*l)+6*u)+g))
    (joinPrice : n + z' ≤ 100000*(w'+t'+l+u))
    (created : r' ≤ c+v) :
    n + z' + r' + l + u ≤ growth s * (w+z+c+l+u) := by
  have sm := Nat.mul_le_mul_left s (show v ≤ 100*(w+z+c+l+u) by omega)
  unfold growth
  have e : v*(2*s+6)=2*(s*v)+6*v := by ring
  rw [e] at test
  let q := w+z+c+l+u
  have se : s*(100*(w+z+c+l+u)) = 100*(s*q) := by unfold q; ring
  rw [se] at sm
  rw [show 1000000000000*(s+1)*(w+z+c+l+u) =
    1000000000000*(s*q) + 1000000000000*(w+z+c+l+u) by unfold q; ring]
  omega

theorem merge_rings {R Z : Set (Cycle s)} (old : Rings r R) (fresh : Rings r Z)
    (apart : ∀ x, onRing Z x → ¬onRing R x) : Rings r (R ∪ Z) := by
  refine ⟨old.finite.union fresh.finite,fun _ h => h.elim (old.regular _) (fresh.regular _),
    fun _ h => h.elim (old.inside _) (fresh.inside _),
    fun _ h => h.elim (old.sub _) (fresh.sub _),?_⟩
  rintro C (h|h) L (g|g) x a b
  · exact old.apart _ h _ g _ a b
  · exact (apart x ⟨L,g,b⟩ ⟨C,h,a⟩).elim
  · exact (apart x ⟨C,h,a⟩ ⟨L,g,b⟩).elim
  · exact fresh.apart _ h _ g _ a b

set_option maxHeartbeats 1400000 in
/-- Decompose all self returns, store whole blocks, then join the remaining
strips simultaneously. All pending and protected claims concern the same events. -/
theorem next_stage (hs : 0 < s)
    (old : ∀ x y, P₀ x y → r.P x y) (fresh : ∀ x y, Q₀ x y → r.P x y)
    (H : Stage r P₀ Q₀ E k V a b' d) :
    ∃ U : Stage r P₀ Q₀ E k V a b' (d+1),
      mass U ≤ growth s * mass H ∧ 4*U.pending.card ≤ 3*H.pending.card := by
  let P := H.P
  let Q := H.Q
  have subP : ∀ x y, P x y → r.P x y := fun x y h => (H.old _ _ h).elim (old _ _) (fresh _ _)
  have subQ : ∀ x y, Q x y → r.P x y := fun x y h => fresh _ _ (H.fresh _ _ h)
  obtain ⟨Y,chart,yc⟩ := chart_by_cost r subQ H.cost
  obtain ⟨W,til,wc,ref⟩ := MateRefine.refine_strip_ends H.til H.sub chart.toSplit
  have align (u : Strip) (hu : u ∈ W) : ∃ L ∈ Y, row u u.len ⊆ L := by
    obtain ⟨_,_,_,_,_,_,last⟩ := ref u hu
    exact last
  obtain ⟨C,J,bad,bsub,bloss,core,save⟩ :=
    all_cores til H.flip hs subP subQ H.pairQ chart align H.pending a b'
  let Z := stored W C
  let L := {x | onRing Z x}
  have flipL : ∀ x, other x ∈ L ↔ x ∈ L := fun _ => Iff.rfl
  have flip : ∀ x ∈ H.D \ L, other x ∈ H.D \ L := fun x hx =>
    ⟨H.flip _ hx.1,fun e => hx.2 ((flipL x).mp e)⟩
  obtain ⟨rings,zc⟩ := stored_rings til H.sub subP subQ core
  obtain ⟨G,split,gc,stable⟩ := test_chart H.sub til core
  have st : steady W C J G := stable
  obtain ⟨M,mt,mc,mref⟩ := core_refine til H.sub split
  obtain ⟨p',W',inc,til'⟩ := restrict_tiling mt H.pair H.dom flipL (uniform_core til core st mref)
  have ref' : refines W W' G := fun u hu => mref _ (inc hu)
  obtain ⟨q',cost⟩ := rest_budget st split H.pairQ subQ H.cost
  have free := free_rest til core H.pair H.free
  have apart := rest_separated core st ref' til' p' q' subQ free
  let T := H.pending.filter (fun i => rest Q W C (a i) (b' i))
  have actual : ∀ i ∈ T, rest Q W C (a i) (b' i) := fun _ hi => (Finset.mem_filter.mp hi).2
  have short' : short (keep P L) ((k+1)*2^d-1) := fun n w walk =>
    H.shortP n w (fun i hi => (walk i hi).1)
  have dom' : ∀ x y, keep P L x y → x ∈ H.D \ L :=
    fun x y h => ⟨H.dom _ _ h.1,h.2⟩
  obtain ⟨X,R,paths,z',pending,sel,left,no,pair,pairQ,avail,few,tiled,price,count,
    psub,quarter,members,selected⟩ :=
    mate_join r til' (Set.Subset.trans Set.sdiff_subset H.sub) p' q'
      (fun x y h => subP x y h.1) (fun x y h => subQ x y h.1) dom' free flip cost short'
      T a b' actual (fun i hi => apart _ _ (actual i hi))
  let N := join (keep P L) X
  have touch : ∀ x, onRing Z x → x ∈ H.D := by
    intro x hx
    obtain ⟨u,v,edge,eq⟩ := stored_outgoing til core _ hx
    have mem := edge.elim (H.dom _ _) (fun q => (H.free _ _ q).1)
    by_cases bit : u.2 = x.2
    · exact (show u = x from Prod.ext eq bit) ▸ mem
    · have hbit : (other u).2 = x.2 := by
        change (!u.2) = x.2
        cases hu : u.2 <;> cases hv : x.2 <;> simp [hu,hv] at bit ⊢
      exact (show other u = x from Prod.ext eq hbit) ▸ H.flip _ mem
  have nextRings := merge_rings H.rings rings (fun x hx => H.apart _ (touch x hx))
  have carry : ∀ x y, protectedPairs ⟨P,H.Z⟩ x y → protectedPairs ⟨N,H.Z ∪ Z⟩ x y := by
    rintro x y (e|⟨c,hc,g⟩)
    · by_cases took : x ∈ L
      · obtain ⟨c,hc,g⟩ := stored_guard til H.pair H.dom core x y e took
        exact Or.inr ⟨c,Or.inr hc,g⟩
      · exact Or.inl (Or.inl ⟨e,took⟩)
    · exact Or.inr ⟨c,Or.inl hc,g⟩
  have use : ∀ x y, P x y ∨ Q x y → join P₀ Q₀ x y :=
    fun x y e => e.elim (H.old _ _) (fun h => Or.inr (H.fresh _ _ h))
  have step := mate_step_bound no (atMost_mono (fun _ _ h => h.1 : ∀ x y, keep P L x y → P x y) H.steps)
  have pow : 0 < (2:ℕ)^d := by positivity
  have kk : 0 < (k+1)*2^d := Nat.mul_pos (Nat.succ_pos k) pow
  have newSteps : atMost N E (2^(d+1)-1) := by
    rw [pow_succ,show (2:ℕ)^d*2-1 = 2*(2^d-1)+1 by omega]
    exact step
  have newShort : short N ((k+1)*2^(d+1)-1) := by
    rw [pow_succ,← Nat.mul_assoc,show (k+1)*2^d*2-1 = 2*((k+1)*2^d-1)+1 by omega]
    exact few
  have spent : s*(H.dropped ∪ bad).card ≤ (d+1)*V.card := by
    refine (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)).trans ?_
    rw [Nat.mul_add,Nat.succ_mul]
    exact Nat.add_le_add H.count (bloss.trans (Finset.card_le_card H.pend))
  have ongoing : ∀ i ∈ V, i ∉ H.dropped ∪ bad → i ∉ pending →
      protectedPairs ⟨N,H.Z ∪ Z⟩ (a i) (b' i) := by
    intro i hi ok out
    by_cases active : i ∈ H.pending
    · rcases guard_or_rest core H.pairQ (H.current _ active)
        (save i active (fun e => ok (Finset.mem_union_right _ e))) with ⟨c,hc,g⟩|e
      · exact Or.inr ⟨c,Or.inr hc,g⟩
      · exact Or.inl (Or.inr (selected i (Finset.mem_filter.mpr ⟨active,e⟩) out))
    · exact carry _ _ (H.kept i hi (fun e => ok (Finset.mem_union_left _ e)) active)
  have subset : T ⊆ H.pending := Finset.filter_subset _ _
  refine ⟨⟨H.D \ L,N,R,paths,H.Z ∪ Z,pending,H.dropped ∪ bad,z',tiled,
    Set.Subset.trans Set.sdiff_subset H.sub,flip,pair,pairQ,
    fun x y e => e.elim (dom' _ _) (fun h => (free _ _ (sel _ _ h)).1),
    fun x y e => ⟨(free _ _ (left _ _ e)).1,avail x y e⟩,
    fun x y e => use _ _ (e.imp And.left (fun h => (sel _ _ h).1)),
    fun x y e => H.fresh _ _ (left _ _ e).1,newShort,newSteps,price,nextRings,
    ?_,?_,?_,?_,fun x y e => carry _ _ (H.carry _ _ e),
    psub.trans (subset.trans H.pend),Finset.union_subset H.loss (bsub.trans H.pend),
    spent,members,ongoing⟩,?_,quarter.trans (Nat.mul_le_mul_left _ (Finset.card_le_card subset))⟩
  · rintro x hx ⟨c,hc|hc,h⟩
    · exact H.apart x hx.1 ⟨c,hc,h⟩
    · exact hx.2 ⟨c,hc,h⟩
  · rintro x ⟨c,hc|hc,h⟩
    · exact H.support x ⟨c,hc,h⟩
    · obtain ⟨u,v,e,eq⟩ := stored_outgoing til core x ⟨c,hc,h⟩
      exact ⟨u,v,use _ _ e,eq⟩
  · rintro c (hc|hc) x y e
    · exact H.arcs c hc x y e
    · exact use _ _ (stored_edges til H.pair H.pairQ core c hc x y e)
  · rintro c (hc|hc) n w len go
    · exact (H.cyclic c hc n w len go).trans (Nat.mul_le_mul_left _ (by rw [pow_succ]; omega))
    · exact (stored_walk_bound til H.pair core H.steps c hc n w len go).trans
        (Nat.mul_le_mul_left _ (by rw [pow_succ]; omega))
  · have shrunk : W'.ncard ≤ W.ncard + 2*G.ncard :=
      (Set.ncard_le_ncard inc mt.finite).trans mc
    exact price_round yc wc gc shrunk le_rfl count
      ((Set.ncard_union_le H.Z Z).trans (Nat.add_le_add le_rfl zc))

end Lax610153Proofs.MateRound
