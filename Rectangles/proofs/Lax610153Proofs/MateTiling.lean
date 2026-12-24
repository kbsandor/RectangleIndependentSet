import Lax610153Proofs.PathTiling
import Lax610153Proofs.DomainCost
import Lax610153Proofs.ClockLaws

namespace Lax610153Proofs.MateTiling

open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Paths
open Lax610153.Strips Lax610153.Bands Lax610153.BandMaps Lax610153.Orientation
open Lax610153.Schedules Lax610153.ItineraryWindows Lax610153.Copies
open Lax610153.Predecessor
open Lax610153.Versions (Record)
open Lax610153Proofs
open scoped Classical

def endpoint (u : Strip) (x : Tick) (side : Bool) : Tick :=
  if side then u.route x u.len else other (u.route x 0)

def endIndex (u : Strip) (side : Bool) : ℕ := if side then u.len else 0

def endDomain (D : Set Tick) (P : System) : Set Tick := {x ∈ D | stop P x}

def endFlip (W : Set Strip) (a b : Tick) : Prop :=
  ∃ u ∈ W, ∃ x ∈ u.start, ∃ side : Bool,
    a = endpoint u x side ∧ b = endpoint u x (!side)

private theorem index_le (u : Strip) (side : Bool) : endIndex u side ≤ u.len := by
  cases side <;> simp [endIndex]

theorem endpoint_position (u : Strip) (x : Tick) (side : Bool) :
    (endpoint u x side).1 = (u.route x (endIndex u side)).1 := by
  cases side <;> rfl

private theorem endpoint_time (u : Strip) (x : Tick) (side : Bool) :
    time (endpoint u x side) = time (u.route x (endIndex u side)) :=
  congrArg Prod.snd (endpoint_position u x side)

variable {D : Set Tick} {P : System} {W : Set Strip}

theorem endpoint_mem (tiling : Tiling D P W)
    (flip : ∀ a ∈ D, other a ∈ D) {u : Strip} (hu : u ∈ W)
    {x : Tick} (hx : x ∈ u.start) (side : Bool) : endpoint u x side ∈ endDomain D P := by
  have trace := (tiling.valid u hu).trace x hx
  cases side with
  | false =>
    exact ⟨flip _ (tiling.inside u hu 0 (Nat.zero_le _) ⟨x, hx, rfl⟩), trace.2.1⟩
  | true =>
    exact ⟨tiling.inside u hu u.len le_rfl ⟨x, hx, rfl⟩, trace.2.2⟩

private theorem tick_at_position {a b : Tick} (same : a.1 = b.1) :
    a = b ∨ a = other b := by
  by_cases copy : a.2 = b.2
  · exact Or.inl (Prod.ext same copy)
  · right
    refine Prod.ext (show a.1 = (other b).1 from same) ?_
    change a.2 = !b.2
    cases ha : a.2 <;> cases hb : b.2 <;> simp_all

theorem endpoint_of_stop (tiling : Tiling D P W) (paired : Paired P) {a : Tick}
    (ha : a ∈ endDomain D P) :
    ∃ u ∈ W, ∃ x ∈ u.start, ∃ side, a = endpoint u x side := by
  obtain ⟨⟨u, i⟩, ⟨⟨hu, hi⟩, x, hx, pos⟩, _⟩ := tiling.rows a ha.1
  change i ≤ u.len at hi
  have trace := (tiling.valid u hu).trace x hx
  rcases tick_at_position pos.symm with eq | eq
  · have li : i = u.len := by
      by_contra ne
      exact ha.2 _ (eq.symm ▸ trace.1 i (lt_of_le_of_ne hi ne))
    exact ⟨u, hu, x, hx, true, by simpa [endpoint, li] using eq⟩
  · have zero : i = 0 := by
      by_contra ne
      have step := trace.1 (i-1) (by omega)
      rw [show i-1+1 = i by omega] at step
      exact ha.2 _ (eq.symm ▸ paired.reverse _ _ step)
    exact ⟨u, hu, x, hx, false, by simpa [endpoint, zero] using eq⟩

theorem endpoint_unique (tiling : Tiling D P W)
    (flip : ∀ a ∈ D, other a ∈ D) {u v : Strip} (hu : u ∈ W) (hv : v ∈ W)
    {x y : Tick} (hx : x ∈ u.start) (hy : y ∈ v.start) {s t : Bool}
    (eq : endpoint u x s = endpoint v y t) : u = v ∧ x = y ∧ s = t := by
  have same := (tiling.rows (endpoint u x s) (endpoint_mem tiling flip hu hx s).1).unique
    (y₁ := (u, endIndex u s)) (y₂ := (v, endIndex v t))
    ⟨⟨hu, index_le u s⟩, x, hx, (endpoint_position u x s).symm⟩
    ⟨⟨hv, index_le v t⟩, y, hy, (endpoint_position v y t).symm.trans (congrArg Prod.fst eq.symm)⟩
  have uv := congrArg Prod.fst same
  change u = v at uv
  subst v
  have idx := congrArg Prod.snd same
  change endIndex u s = endIndex u t at idx
  have eqTime := (endpoint_time u x s).symm.trans
    ((congrArg time eq).trans (endpoint_time u y t))
  rw [← idx] at eqTime
  obtain ⟨c, clock, read⟩ := (tiling.valid u hu).transport _ (index_le u s)
  rw [read x hx, read y hy] at eqTime
  have xyTime := clock.mono.elim (fun inc => inc.injective eqTime) (fun dec => dec.injective eqTime)
  have copy := (tiling.valid u hu).interval 0 (Nat.zero_le _)
  have sameCopyXY : sameCopy x y := by
    have beginAt := (tiling.valid u hu).beginAt
    apply copy.fixed
    · exact ⟨x, hx, beginAt x hx⟩
    · exact ⟨y, hy, beginAt y hy⟩
  have xy : x = y := Prod.ext (Prod.ext sameCopyXY.1 xyTime) sameCopyXY.2
  subst y
  refine ⟨rfl, rfl, ?_⟩
  have notOther (a : Tick) : other a ≠ a := by
    obtain ⟨a,b⟩ := a
    cases b <;> simp [other]
  cases s <;> cases t
  · rfl
  · have zero : u.len = 0 := by simpa [endIndex] using idx.symm
    exact (notOther (u.route x 0) (by simpa [endpoint, zero] using eq)).elim
  · have zero : u.len = 0 := by simpa [endIndex] using idx
    exact (notOther (u.route x 0) (by simpa [endpoint, zero] using eq.symm)).elim
  · rfl

theorem end_flip_paired (tiling : Tiling D P W) (flip : ∀ a ∈ D, other a ∈ D) :
    Paired (endFlip W) := by
  constructor
  · rintro a b ⟨u, hu, x, hx, s, rfl, rfl⟩
    exact ⟨u, hu, x, hx, !s, rfl, by simp⟩
  · have unique : ∀ a b c, endFlip W a b → endFlip W a c → b = c := by
      rintro a b c ⟨u, hu, x, hx, s, rfl, rfl⟩ ⟨v, hv, y, hy, t, eq, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := endpoint_unique tiling flip hu hv hx hy eq
      rfl
    exact ⟨unique, fun a b c hab hac => unique a b c
      (by obtain ⟨u, hu, x, hx, s, rfl, rfl⟩ := hab; exact ⟨u, hu, x, hx, !s, rfl, by simp⟩)
      (by obtain ⟨u, hu, x, hx, s, rfl, rfl⟩ := hac; exact ⟨u, hu, x, hx, !s, rfl, by simp⟩)⟩
  · rintro a ⟨u, hu, x, hx, s, rfl, eq⟩
    have impossible := (endpoint_unique tiling flip hu hu hx hx eq).2.2
    cases s <;> simp at impossible

theorem end_flip_domain (tiling : Tiling D P W) (paired : Paired P)
    (flip : ∀ a ∈ D, other a ∈ D) : dom (endFlip W) = endDomain D P := by
  ext a
  constructor
  · rintro ⟨_, u, hu, x, hx, s, rfl, _⟩
    exact endpoint_mem tiling flip hu hx s
  · intro ha
    obtain ⟨u, hu, x, hx, s, rfl⟩ := endpoint_of_stop tiling paired ha
    exact ⟨endpoint u x (!s), u, hu, x, hx, s, rfl, rfl⟩

theorem endpoint_map {u : Strip} (path : Path P u) (s : Bool) :
    LocalMap u.start (fun x => endpoint u x s) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy
    have same := (path.interval (endIndex u s) (index_le u s)).fixed _ ⟨x, hx, rfl⟩
      _ ⟨y, hy, rfl⟩
    cases s
    · exact ⟨same.1, congrArg Bool.not same.2⟩
    · exact same
  · obtain ⟨c, clock, read⟩ := path.transport (endIndex u s) (index_le u s)
    exact ⟨c, clock, fun x hx => (endpoint_time u x s).trans (read x hx)⟩

theorem end_flip_split (tiling : Tiling D P W) (paired : Paired P)
    (flip : ∀ a ∈ D, other a ∈ D) :
    ∃ F : Set (Set Tick), Split (endDomain D P) F ∧ F.ncard ≤ 2*W.ncard ∧
      (∀ I ∈ F, LocalMap I (mate (endFlip W))) ∧
      ∀ I ∈ F, ∃ u ∈ W, ∃ s, I = (fun x => endpoint u x s) '' u.start := by
  let E := W ×ˢ (Set.univ : Set Bool)
  let intervals (j : Strip × Bool) := (fun x => endpoint j.1 x j.2) '' j.1.start
  let F := intervals '' E
  have finite : E.Finite := tiling.finite.prod Set.finite_univ
  have marker (u : Strip) (hu : u ∈ W) (s : Bool) := endpoint_map (tiling.valid u hu) s
  have revs := end_flip_paired tiling flip
  refine ⟨F, ⟨⟨finite.image _, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨u,s⟩, hu, rfl⟩
    have maps := marker u hu.1 s
    obtain ⟨c, clock, read⟩ := maps.read
    have start : Band u.start := by
      have eq : row u 0 = u.start := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          change u.route y 0 ∈ u.start
          rwa [(tiling.valid u hu.1).beginAt y hy]
        · intro hx
          exact ⟨x, hx, (tiling.valid u hu.1).beginAt x hx⟩
      exact eq ▸ (tiling.valid u hu.1).interval 0 (Nat.zero_le _)
    exact band_image start maps.fixed clock read
  · rintro _ ⟨⟨u,s⟩, hu, rfl⟩ _ ⟨⟨v,t⟩, hv, rfl⟩ distinct
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, same⟩
    obtain ⟨rfl, _, rfl⟩ := endpoint_unique tiling flip hv.1 hu.1 hy hx same
    exact distinct rfl
  · ext a
    constructor
    · rintro ⟨_, ⟨⟨u,s⟩, hu, rfl⟩, x, hx, rfl⟩
      exact endpoint_mem tiling flip hu.1 hx s
    · intro ha
      obtain ⟨u, hu, x, hx, s, rfl⟩ := endpoint_of_stop tiling paired ha
      have key : (u,s) ∈ E := ⟨hu, Set.mem_univ _⟩
      exact ⟨intervals (u,s), Set.mem_image_of_mem _ key, x, hx, rfl⟩
  · apply (Set.ncard_image_le finite).trans
    change (W ×ˢ (Set.univ : Set Bool)).ncard ≤ 2*W.ncard
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card]
    simp [Nat.mul_comm]
  · rintro _ ⟨⟨u,s⟩, hu, rfl⟩
    have sends (x : Tick) (hx : x ∈ u.start) :
        mate (endFlip W) (endpoint u x s) = endpoint u x (!s) :=
      mate_edge revs ⟨u, hu.1, x, hx, s, rfl, rfl⟩
    obtain ⟨a, aClock, aRead⟩ := (marker u hu.1 s).read
    obtain ⟨b, bClock, bRead⟩ := (marker u hu.1 (!s)).read
    refine ⟨?_, _, clock_comp (clock_inv aClock) bClock, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [sends x hx, sends y hy]
      exact (marker u hu.1 (!s)).fixed x hx y hy
    · rintro _ ⟨x, hx, rfl⟩
      rw [sends x hx, bRead x hx, aRead x hx, Function.leftInverse_invFun aClock.bij.1]
  · rintro _ ⟨⟨u,s⟩, hu, rfl⟩
    exact ⟨u, hu.1, s, rfl⟩

theorem three_jump_windows {E : Set Tick} {F : Set (Set Tick)} (h : Split E F)
    {f g : Tick → Tick} (bf : Function.Bijective f) (bg : Function.Bijective g)
    (ef : f '' E = E) (eg : g '' E = E)
    (mf : ∀ I ∈ F, LocalMap I f) (mg : ∀ I ∈ F, LocalMap I g) :
    ∃ H : Set (Set Tick), Split E H ∧ H.ncard ≤ 4*F.ncard ∧
      ∀ I ∈ H, ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, ∃ J ∈ F,
        I ⊆ A ∧ Set.MapsTo f I B ∧ Set.MapsTo (g ∘ f) I C ∧
          Set.MapsTo (f ∘ g ∘ f) I J := by
  obtain ⟨F₁, h₁, n₁, p₁⟩ := window_split h h bf ef mf
  obtain ⟨F₂, h₂, n₂, p₂⟩ := window_split h h₁ bg eg mg
  obtain ⟨H, hH, nH, pH⟩ := window_split h h₂ bf ef mf
  refine ⟨H, hH, by omega, ?_⟩
  intro I hi
  obtain ⟨A, hA, B₂, hB₂, incA, mapB₂⟩ := pH I hi
  obtain ⟨B, hB, C₁, hC₁, incB, mapC₁⟩ := p₂ B₂ hB₂
  obtain ⟨C, hC, J, hJ, incC, mapJ⟩ := p₁ C₁ hC₁
  exact ⟨A, hA, B, hB, C, hC, J, hJ, incA, fun _ hx => incB (mapB₂ hx),
    fun _ hx => incC (mapC₁ (mapB₂ hx)), fun _ hx => mapJ (mapC₁ (mapB₂ hx))⟩

private theorem mate_preserves {E : Set Tick} {Q : System} (p : Paired Q)
    (source : ∀ x y, Q x y → x ∈ E) : mate Q '' E = E := by
  have maps : Set.MapsTo (mate Q) E E := by
    intro x hx
    by_cases stopped : stop Q x
    · have eq : mate Q x = x := mate_stop stopped
      exact eq.symm ▸ hx
    · exact source _ _ (p.reverse _ _ (mate_go stopped))
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact maps hx
  · intro y hy
    exact ⟨mate Q y, maps hy, mate_square p y⟩

private theorem map_restrict {I J : Set Tick} {f : Tick → Tick} (h : LocalMap J f)
    (sub : I ⊆ J) : LocalMap I f := by
  obtain ⟨c, clock, read⟩ := h.read
  exact ⟨fun x hx y hy => h.fixed x (sub hx) y (sub hy), c, clock,
    fun x hx => read x (sub hx)⟩

/-- The complete compressed itinerary uses only three transitions. Old
end reversals do not contribute their ordinary walk lengths to the count. -/
theorem mate_end_windows {B : Cell} {A : Source B} {m s t : ℕ}
    (r : Record A m s) {Q : System} (tiling : Tiling D P W) (subD : D ⊆ states r)
    (paired : Paired P) (pQ : Paired Q) (subQ : ∀ x y, Q x y → r.P x y)
    (freeQ : ∀ x y, Q x y → x ∈ endDomain D P)
    (flip : ∀ x ∈ D, other x ∈ D) (cost : domainCost Q t) :
    ∃ F H : Set (Set Tick), Split (endDomain D P) F ∧
      Split (endDomain D P) H ∧
      H.ncard ≤ 4*(2*W.ncard + (24*(t + 2*r.D.ncard) + 6*A.U.ncard)) ∧
      (∀ I ∈ F, (∃ u ∈ W, ∃ side, I ⊆ (fun x => endpoint u x side) '' u.start) ∧
        (∀ x ∈ I, ∀ y ∈ I, stop Q x ↔ stop Q y) ∧
        LocalMap I (mate (endFlip W)) ∧ LocalMap I (mate Q)) ∧
      ∀ I ∈ H, ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, ∃ J ∈ F,
        I ⊆ A ∧ Set.MapsTo (mate (endFlip W)) I B ∧
        Set.MapsTo (mate Q ∘ mate (endFlip W)) I C ∧
        Set.MapsTo (mate (endFlip W) ∘ mate Q ∘ mate (endFlip W)) I J := by
  obtain ⟨E, es, en, eMap, named⟩ := end_flip_split tiling paired flip
  obtain ⟨L, lf, ln, lb, lc⟩ := cost
  have live (I : Set Tick) (hi : I ∈ L) : I ⊆ states r := by
    intro x hx
    have inc : x ∈ dom Q := lc ▸ Set.mem_sUnion_of_mem hx hi
    obtain ⟨y, h⟩ := inc
    exact subD (freeQ x y h).1
  obtain ⟨G, chart, gn⟩ := domain_charts r subQ L lf
    (fun I hi => ⟨lb I hi, live I hi⟩) (fun x => by rw [lc]; rfl)
  let F := overlap E G
  obtain ⟨pieces, nF⟩ := band_overlay es.toPieces chart.toPieces
  have split : Split (endDomain D P) F := by
    refine ⟨pieces, ?_⟩
    ext x
    constructor
    · rintro ⟨_, ⟨_, I, hI, _, _, rfl⟩, hx⟩
      exact es.union ▸ Set.mem_sUnion_of_mem hx.1 hI
    · intro hx
      obtain ⟨I, hI, xI⟩ := Set.mem_sUnion.mp (es.union.symm ▸ hx)
      obtain ⟨J, hJ, xJ⟩ := Set.mem_sUnion.mp (chart.union.symm ▸ subD hx.1)
      exact ⟨I ∩ J, ⟨⟨x, xI, xJ⟩, I, hI, J, hJ, rfl⟩, xI, xJ⟩
  have facts (I : Set Tick) (hi : I ∈ F) :
      (∃ u ∈ W, ∃ side, I ⊆ (fun x => endpoint u x side) '' u.start) ∧
      (∀ x ∈ I, ∀ y ∈ I, stop Q x ↔ stop Q y) ∧
      LocalMap I (mate (endFlip W)) ∧ LocalMap I (mate Q) := by
    obtain ⟨_, E₀, he, G₀, hg, rfl⟩ := hi
    obtain ⟨u, hu, side, rfl⟩ := named E₀ he
    have moves := turn_clock r subQ chart hg
    obtain ⟨c, clock, read⟩ := moves.read
    refine ⟨⟨u, hu, side, Set.inter_subset_left⟩,
      fun x hx y hy => chart.status _ hg x hx.2 y hy.2,
      map_restrict (eMap _ he) Set.inter_subset_left, ?_⟩
    refine ⟨?_, c, clock, fun x hx => read x hx.2⟩
    intro x hx y hy
    have same := moves.fixed x hx.2 y hy.2
    exact ⟨same.1, by simpa only [turn, other, Bool.not_not] using congrArg Bool.not same.2⟩
  have jf := end_flip_paired tiling flip
  have sourceJ (x y) (h : endFlip W x y) : x ∈ endDomain D P := by
    rw [← end_flip_domain tiling paired flip]
    exact ⟨y, h⟩
  obtain ⟨H, hH, count, windows⟩ := three_jump_windows split (mate_square jf).bijective
    (mate_square pQ).bijective (mate_preserves jf sourceJ) (mate_preserves pQ freeQ)
    (fun I hi => (facts I hi).2.2.1) (fun I hi => (facts I hi).2.2.2)
  have bound : F.ncard ≤ 2*W.ncard + (24*(t + 2*r.D.ncard) + 6*A.U.ncard) :=
    (show F.ncard ≤ E.ncard + G.ncard from nF).trans
    (Nat.add_le_add en (gn.trans (by omega)))
  exact ⟨F, H, split, hH, count.trans (Nat.mul_le_mul_left _ bound), facts, windows⟩

private theorem end_route_formula (p : Paired P) {u : Strip} (path : Path P u)
    {x : Tick} (hx : x ∈ u.start) (s : Bool) (i : ℕ) (hi : i ≤ u.len) :
    route P (other (endpoint u x s)) i =
      if s then other (u.route x (u.len-i)) else u.route x i := by
  cases s
  · simpa only [endpoint, Bool.false_eq_true, if_false, other_other] using
      route_at p (path.trace x hx).1 i hi
  · simpa only [endpoint, if_true, flipPath, Nat.sub_zero] using
      route_at p (reverse_complete p (path.trace x hx)).1 i hi

private theorem end_run_complete (p : Paired P) {u : Strip} (path : Path P u)
    {x : Tick} (hx : x ∈ u.start) (s : Bool) :
    complete P u.len (route P (other (endpoint u x s))) := by
  let a := fun i => if s then other (u.route x (u.len-i)) else u.route x i
  have traced : complete P u.len a := by
    cases s
    · exact path.trace x hx
    · exact reverse_complete p (path.trace x hx)
  have eq (i : ℕ) (hi : i ≤ u.len) := end_route_formula p path hx s i hi
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [eq i hi.le, eq (i+1) hi]
    exact traced.1 i hi
  · rw [eq 0 (Nat.zero_le _)]
    exact traced.2.1
  · rw [eq _ le_rfl]
    exact traced.2.2

/-- Starting at the other copy of an outward endpoint traverses one
old path. Every ordinary row keeps its original clock, composed with
the inverse of the clock at the chosen end. -/
theorem end_run_data (tiling : Tiling D P W) (p : Paired P)
    (flip : ∀ a ∈ D, other a ∈ D) {u : Strip} (hu : u ∈ W) (s : Bool)
    {I : Set Tick} (sub : I ⊆ (fun x => endpoint u x s) '' u.start) :
    (∀ a ∈ I, complete P u.len (route P (other a)) ∧
      route P (other a) u.len = mate (endFlip W) a) ∧
      ∀ i ≤ u.len, LocalMap I (fun a => route P (other a) i) := by
  have path := tiling.valid u hu
  have mp := end_flip_paired tiling flip
  refine ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := sub ha
    refine ⟨end_run_complete p path hx s, ?_⟩
    rw [end_route_formula p path hx s _ le_rfl,
      mate_edge mp (show endFlip W (endpoint u x s) (endpoint u x (!s)) from
        ⟨u,hu,x,hx,s,rfl,rfl⟩)]
    cases s <;> simp [endpoint]
  · intro i hi
    let j := if s then u.len-i else i
    have ji : j ≤ u.len := by cases s <;> simp [j,hi]
    have band := path.interval j ji
    obtain ⟨a, ak, ar⟩ := (endpoint_map path s).read
    obtain ⟨b, bk, br⟩ := path.transport j ji
    refine ⟨?_, _, clock_comp (clock_inv ak) bk, ?_⟩
    · intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := sub hx
      obtain ⟨y', hy', rfl⟩ := sub hy
      have copy := band.fixed _ ⟨x',hx',rfl⟩ _ ⟨y',hy',rfl⟩
      rw [end_route_formula p path hx' s i hi, end_route_formula p path hy' s i hi]
      cases s
      · exact copy
      · exact ⟨copy.1, congrArg Bool.not copy.2⟩
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := sub hx
      rw [end_route_formula p path hz s i hi, ar z hz, Function.leftInverse_invFun ak.bij.1]
      cases s <;> exact br z hz

private theorem local_congr {I : Set Tick} {f g : Tick → Tick} (h : LocalMap I f)
    (eq : ∀ x ∈ I, g x = f x) : LocalMap I g := by
  obtain ⟨c,k,v⟩ := h.read
  exact ⟨fun x hx y hy => by rw [eq x hx, eq y hy]; exact h.fixed x hx y hy,
    c,k,fun x hx => by rw [eq x hx]; exact v x hx⟩

private theorem local_comp {I J : Set Tick} {f g : Tick → Tick}
    (a : LocalMap I f) (b : LocalMap J g) (stay : Set.MapsTo f I J) :
    LocalMap I (g ∘ f) := by
  obtain ⟨c,k,v⟩ := a.read
  obtain ⟨d,l,w⟩ := b.read
  refine ⟨fun x hx y hy => b.fixed _ (stay hx) _ (stay hy), _, clock_comp k l, ?_⟩
  intro x hx
  change time (g (f x)) = d (c (time x))
  rw [w _ (stay hx), v x hx]

private theorem union_complete {Q : System} {a : ℕ → Tick} {n : ℕ}
    (trace : complete P n a) (left : stop Q (other (a 0))) (right : stop Q (a n)) :
    complete (fun x y => P x y ∨ Q x y) n a :=
  ⟨fun i hi => Or.inl (trace.1 i hi), fun y h => h.elim (trace.2.1 y) (left y),
    fun y h => h.elim (trace.2.2 y) (right y)⟩

private def concat (a b : ℕ → Tick) (n : ℕ) (i : ℕ) :=
  if i ≤ n then a i else b (i-(n+1))

private theorem union_concat {Q : System} {a b : ℕ → Tick} {n m : ℕ}
    (left : complete P n a) (right : complete P m b)
    (start : stop Q (other (a 0))) (finish : stop Q (b m))
    (join : Q (a n) (other (b 0))) :
    complete (fun x y => P x y ∨ Q x y) (n+1+m) (concat a b n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    by_cases early : i < n
    · have step := left.1 i early
      exact Or.inl (by
        simpa only [concat, if_pos early.le, if_pos (show i+1 ≤ n by omega)] using step)
    by_cases middle : i = n
    · subst i
      exact Or.inr (by
        simpa only [concat, if_pos le_rfl,
          if_neg (show ¬ n+1 ≤ n by omega), Nat.sub_self] using join)
    · have idx : i+1-(n+1) = (i-(n+1))+1 := by omega
      have step := right.1 (i-(n+1)) (by omega)
      exact Or.inl (by
        simpa only [concat, if_neg (show ¬ i ≤ n by omega),
          if_neg (show ¬ i+1 ≤ n by omega), idx] using step)
  · intro y h
    have atStart : concat a b n 0 = a 0 := by simp [concat]
    rw [atStart] at h
    exact h.elim (left.2.1 y) (start y)
  · intro y h
    have atEnd : concat a b n (n+1+m) = b m := by
      simp only [concat, if_neg (show ¬n+1+m≤n by omega), show n+1+m-(n+1) = m by omega]
    rw [atEnd] at h
    exact h.elim (right.2.2 y) (finish y)

private theorem route_exact {R : System} (p : Paired R) {a : ℕ → Tick} {n : ℕ}
    (trace : complete R n a) :
    complete R n (route R (a 0)) ∧ ∀ i ≤ n, route R (a 0) i = a i := by
  have eq := route_at p trace.1
  refine ⟨⟨?_, ?_, ?_⟩, eq⟩
  · intro i hi
    rw [eq i hi.le, eq (i+1) hi]
    exact trace.1 i hi
  · rw [eq 0 (Nat.zero_le _)]
    exact trace.2.1
  · rw [eq n le_rfl]
    exact trace.2.2

/-- Start with an outward endpoint on a band, traverse its old path,
and, if the opposite endpoint is linked, traverse exactly one more
old path. The ordinary route inherits clocks for all its rows. -/
theorem mate_window_transport {Q : System} (tiling : Tiling D P W) (p : Paired P)
    (q : Paired Q) (pq : Paired (fun x y => P x y ∨ Q x y))
    (flip : ∀ a ∈ D, other a ∈ D)
    (oneEnd : ∀ u ∈ W, ∀ x ∈ u.start, ∀ side,
      ¬stop Q (endpoint u x side) → stop Q (endpoint u x (!side)))
    {I B C : Set Tick} {u v : Strip} (hu : u ∈ W) (hv : v ∈ W) (s t : Bool)
    (Ine : I.Nonempty)
    (start : ∀ a ∈ I, stop Q a)
    (firstStrip : I ⊆ (fun x => endpoint u x s) '' u.start)
    (secondStrip : C ⊆ (fun x => endpoint v x t) '' v.start)
    (jmap : LocalMap I (mate (endFlip W))) (qmap : LocalMap B (mate Q))
    (firstJump : Set.MapsTo (mate (endFlip W)) I B)
    (secondJump : Set.MapsTo (mate Q ∘ mate (endFlip W)) I C)
    (status : ∀ x ∈ B, ∀ y ∈ B, stop Q x ↔ stop Q y) :
    ∃ n, (∀ a ∈ I, complete (fun x y => P x y ∨ Q x y) n
      (route (fun x y => P x y ∨ Q x y) (other a))) ∧
      ∀ i ≤ n, LocalMap I (fun a => route (fun x y => P x y ∨ Q x y) (other a) i) := by
  let R : System := fun x y => P x y ∨ Q x y
  let J := mate (endFlip W)
  let g := mate Q ∘ J
  have first := end_run_data tiling p flip hu s firstStrip
  have second := end_run_data tiling p flip hv t secondStrip
  obtain ⟨a₀, h₀⟩ := Ine
  have jb (a) (ha : a ∈ I) : stop Q (J a) ↔ stop Q (J a₀) :=
    status _ (firstJump ha) _ (firstJump h₀)
  by_cases stop₀ : stop Q (J a₀)
  · have reads (a) (ha : a ∈ I) :
        complete R u.len (route R (other a)) ∧
        ∀ i ≤ u.len, route R (other a) i = route P (other a) i := by
      have run := (first.1 a ha).1
      have last := (first.1 a ha).2
      have done := (jb a ha).mpr stop₀
      have all := union_complete run (by simpa only [route_zero, other_other] using start a ha)
        (by simpa only [last] using done)
      simpa only [route_zero] using route_exact pq all
    exact ⟨u.len, fun a ha => (reads a ha).1, fun i hi =>
      local_congr (first.2 i hi) (fun a ha => (reads a ha).2 i hi)⟩
  · have connected (a) (ha : a ∈ I) : Q (J a) (g a) :=
      mate_go (fun closed => stop₀ ((jb a ha).mp closed))
    have last (a) (ha : a ∈ I) : stop Q (J (g a)) := by
      obtain ⟨x,hx,eq⟩ := secondStrip (secondJump ha)
      change endpoint v x t = g a at eq
      have active : ¬stop Q (endpoint v x t) := by
        intro halt
        exact halt _ (eq.symm ▸ q.reverse _ _ (connected a ha))
      have done := oneEnd v hv x hx t active
      have edge : endFlip W (g a) (endpoint v x (!t)) :=
        ⟨v,hv,x,hx,t,eq.symm,rfl⟩
      have atLast : J (g a) = endpoint v x (!t) :=
        mate_edge (end_flip_paired tiling flip) edge
      rwa [atLast]
    let n := u.len + 1 + v.len
    let walks (a : Tick) := concat (route P (other a)) (route P (other (g a))) u.len
    have reads (a) (ha : a ∈ I) :
        complete R n (route R (other a)) ∧ ∀ i ≤ n, route R (other a) i = walks a i := by
      have firstA := first.1 a ha
      have secondA := second.1 (g a) (secondJump ha)
      have all := union_concat firstA.1 secondA.1
        (by simpa only [route_zero, other_other] using start a ha)
        (by simpa only [secondA.2] using last a ha)
        (by simpa only [firstA.2, route_zero, other_other] using connected a ha)
      have begin : walks a 0 = other a := by simp [walks, concat, route_zero]
      simpa only [walks, n, begin] using (show complete R n (route R (walks a 0)) ∧
        ∀ i ≤ n, route R (walks a 0) i = walks a i from route_exact pq all)
    refine ⟨n, fun a ha => (reads a ha).1, ?_⟩
    intro i hi
    have baseline : LocalMap I (fun a => walks a i) := by
      by_cases old : i ≤ u.len
      · exact local_congr (first.2 i old) (fun a _ => by simp [walks, concat, old])
      · have later : i-(u.len+1) ≤ v.len := by dsimp [n] at hi; omega
        exact local_congr (local_comp (local_comp jmap qmap firstJump)
          (second.2 _ later) secondJump) (fun a _ => by simp [walks, concat, old, g, J])
    exact local_congr baseline (fun a ha => (reads a ha).2 i hi)

end Lax610153Proofs.MateTiling
