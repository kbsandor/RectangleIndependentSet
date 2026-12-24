import Lax610153.Strips
import Lax610153Proofs.BandOverlay
import Lax610153Proofs.ClockBand

namespace Lax610153Proofs.MateRefine

open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Strips Lax610153.Bands Lax610153.Schedules

private def endIndex (u : Strip) (last : Bool) : ℕ := if last then u.len else 0

private theorem end_le (u : Strip) (last : Bool) : endIndex u last ≤ u.len := by
  cases last <;> simp [endIndex]

private theorem start_band {P : System} {u : Strip} (path : Path P u) : Band u.start := by
  have same : row u 0 = u.start := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa only [path.beginAt x hx] using hx
    · intro hz
      exact ⟨z,hz,path.beginAt z hz⟩
  rw [← same]
  exact path.interval 0 (Nat.zero_le _)

private theorem unique_location {P : System} {D : Set Tick} {W : Set Strip}
    (til : Tiling D P W) {u v : Strip} (hu : u ∈ W) (hv : v ∈ W)
    {i j : ℕ} (hi : i ≤ u.len) (hj : j ≤ v.len) {x y : Tick}
    (hx : x ∈ u.start) (hy : y ∈ v.start) (same : (u.route x i).1 = (v.route y j).1) :
    (u,i) = (v,j) := by
  have member := til.inside u hu i hi ⟨x,hx,rfl⟩
  obtain ⟨w,_,only⟩ := til.rows _ member
  exact (only (u,i) ⟨⟨hu,hi⟩,x,hx,rfl⟩).trans
    (only (v,j) ⟨⟨hv,hj⟩,y,hy,same.symm⟩).symm

private theorem row_pos_injective {P : System} {u : Strip} (path : Path P u)
    {i : ℕ} (hi : i ≤ u.len) {x y : Tick} (hx : x ∈ u.start) (hy : y ∈ u.start)
    (same : (u.route x i).1 = (u.route y i).1) : x = y := by
  have stamp : time (u.route x i) = time (u.route y i) := congrArg Prod.snd same
  obtain ⟨c,clock,read⟩ := path.transport i hi
  rw [read x hx, read y hy] at stamp
  have both := (start_band path).fixed x hx y hy
  exact Prod.ext (Prod.ext both.1 (clock.bij.1 stamp)) both.2

private def restrictRow (u : Strip) (i : ℕ) (K : Set Tick) : Strip :=
  { u with start := u.start ∩ (fun x => u.route x i) ⁻¹' K }

private theorem restrict_path {P : System} {u : Strip} (path : Path P u)
    {i : ℕ} (hi : i ≤ u.len) {K : Set Tick} (band : Band K) (sub : K ⊆ row u i) :
    Path P (restrictRow u i K) := by
  obtain ⟨c,clock,read⟩ := path.transport i hi
  have start : Band (restrictRow u i K).start := by
    apply band_preimage (start_band path) band
      (fun x hx y hy => (path.interval i hi).fixed _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩) clock read
    obtain ⟨z,hz⟩ := band.nonempty
    obtain ⟨x,hx,rfl⟩ := sub hz
    exact ⟨x,hx,hz⟩
  refine ⟨fun x hx => path.beginAt x hx.1, fun x hx => path.trace x hx.1,
    fun x hx => path.orient x hx.1, ?_, ?_⟩
  · intro j hj
    obtain ⟨d,cl,rd⟩ := path.transport j hj
    exact band_image start (fun x hx y hy => (path.interval j hj).fixed _
      ⟨x,hx.1,rfl⟩ _ ⟨y,hy.1,rfl⟩) cl (fun x hx => rd x hx.1)
  · intro j hj
    obtain ⟨d,cl,rd⟩ := path.transport j hj
    exact ⟨d,cl,fun x hx => rd x hx.1⟩

private theorem refine_side {D M : Set Tick} {P : System} {W : Set Strip} {G : Set (Set Tick)}
    (til : Tiling D P W) (sub : D ⊆ M) (split : Split M G) (last : Bool) :
    ∃ W', Tiling D P W' ∧ W'.ncard ≤ W.ncard + G.ncard ∧
      ∀ v ∈ W', ∃ u ∈ W, v.route = u.route ∧ v.len = u.len ∧ v.start ⊆ u.start ∧
        ∃ J ∈ G, row v (endIndex v last) ⊆ J := by
  let endRow (u : Strip) := row u (endIndex u last)
  let F := endRow '' W
  have piecesF : Pieces F := by
    refine ⟨til.finite.image _, ?_, ?_⟩
    · rintro _ ⟨u,hu,rfl⟩
      exact (til.valid u hu).interval _ (end_le u last)
    · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ ne
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
      have loc := unique_location til hu hv (end_le u last) (end_le v last) hx hy
        (by simpa using (congrArg Prod.fst eq).symm)
      exact ne (congrArg endRow (congrArg Prod.fst loc))
  let O := overlap F G
  obtain ⟨piecesO,countO⟩ := band_overlay piecesF split.toPieces
  let pairs := {p : Strip × Set Tick | p.1 ∈ W ∧ p.2 ∈ O ∧ p.2 ⊆ endRow p.1}
  have finitePairs : pairs.Finite :=
    (til.finite.prod piecesO.finite).subset (fun _ h => ⟨h.1,h.2.1⟩)
  have uniquePair : Set.InjOn Prod.snd pairs := by
    rintro ⟨u,K⟩ hu ⟨v,L⟩ hv eq
    change K = L at eq
    subst L
    obtain ⟨z,hz⟩ := (piecesO.band K hu.2.1).nonempty
    obtain ⟨x,hx,ex⟩ := hu.2.2 hz
    obtain ⟨y,hy,ey⟩ := hv.2.2 hz
    have h := unique_location til hu.1 hv.1 (end_le u last) (end_le v last) hx hy
      (by simpa using (congrArg Prod.fst (ex.trans ey.symm)))
    have same : u = v := congrArg Prod.fst h
    exact Prod.ext same rfl
  let make (p : Strip × Set Tick) := restrictRow p.1 (endIndex p.1 last) p.2
  let W' := make '' pairs
  have finiteNew : W'.Finite := finitePairs.image _
  have count : W'.ncard ≤ W.ncard + G.ncard :=
    (Set.ncard_image_le finitePairs).trans
      ((Set.ncard_le_ncard_of_injOn Prod.snd (fun _ h => h.2.1) uniquePair piecesO.finite).trans
        (countO.trans (Nat.add_le_add_right (Set.ncard_image_le til.finite) _)))
  have finiteRows : (locations W').Finite := by
    apply (finiteNew.prod (til.countable.image Prod.snd)).subset
    rintro ⟨v,i⟩ ⟨hv,hi⟩
    refine ⟨hv,?_⟩
    obtain ⟨⟨u,K⟩,hu,rfl⟩ := hv
    exact ⟨(u,i),⟨hu.1,hi⟩,rfl⟩
  refine ⟨W', ⟨finiteNew, ?_, ?_, ?_, finiteRows⟩, count, ?_⟩
  · rintro _ ⟨⟨u,K⟩,hu,rfl⟩
    exact restrict_path (til.valid u hu.1) (end_le u last) (piecesO.band K hu.2.1) hu.2.2
  · rintro _ ⟨⟨u,K⟩,hu,rfl⟩ i hi z ⟨x,hx,rfl⟩
    exact til.inside u hu.1 i hi ⟨x,hx.1,rfl⟩
  · intro z hz
    obtain ⟨⟨u,i⟩,⟨⟨hu,hi⟩,x,hx,position⟩,oldUnique⟩ := til.rows z hz
    let y := u.route x (endIndex u last)
    have yEnd : y ∈ endRow u := ⟨x,hx,rfl⟩
    have yM : y ∈ M := sub (til.inside u hu _ (end_le u last) yEnd)
    obtain ⟨J,hJ,yJ⟩ := Set.mem_sUnion.mp (split.union.symm ▸ yM)
    let K := endRow u ∩ J
    have yK : y ∈ K := ⟨yEnd,yJ⟩
    have hK : K ∈ O :=
      ⟨⟨y,yK⟩,endRow u,Set.mem_image_of_mem _ hu,J,hJ,rfl⟩
    have key : (u,K) ∈ pairs := ⟨hu,hK,Set.inter_subset_left⟩
    refine ⟨(make (u,K),i),⟨⟨⟨(u,K),key,rfl⟩,hi⟩,x,⟨hx,yK⟩,position⟩,?_⟩
    rintro ⟨v,j⟩ ⟨⟨hv,hj⟩,w,hw,here⟩
    obtain ⟨⟨t,L⟩,hL,rfl⟩ := hv
    have same := oldUnique (t,j) ⟨⟨hL.1,hj⟩,w,hw.1,here⟩
    have stripEq : t = u := congrArg Prod.fst same
    have rowEq : j = i := congrArg Prod.snd same
    subst t
    subst j
    have wx : w = x := row_pos_injective (til.valid u hu) hi hw.1 hx (here.trans position.symm)
    subst w
    have eq : L = K := by
      by_contra ne
      exact Set.disjoint_left.mp (piecesO.apart hL.2.1 hK ne) hw.2 yK
    subst L
    rfl
  · rintro _ ⟨⟨u,K⟩,hu,rfl⟩
    obtain ⟨_,I,hI,J,hJ,eq⟩ := hu.2.1
    change K = I ∩ J at eq
    refine ⟨u,hu.1,rfl,rfl,Set.inter_subset_left,J,hJ,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have member := hx.2
    change u.route x (endIndex u last) ∈ K at member
    rw [eq] at member
    exact member.2

/-- Restricting a strip to two prescribed end bands preserves all
its rows and routes. Each overlay adds at most the number of bands. -/
theorem refine_strip_ends {D M : Set Tick} {P : System} {W : Set Strip} {G : Set (Set Tick)}
    (tiling : Tiling D P W) (sub : D ⊆ M) (split : Split M G) :
    ∃ W', Tiling D P W' ∧ W'.ncard ≤ W.ncard + 2*G.ncard ∧
      ∀ v ∈ W', ∃ u ∈ W, v.route = u.route ∧ v.len = u.len ∧ v.start ⊆ u.start ∧
        (∃ I ∈ G, row v 0 ⊆ I) ∧ ∃ J ∈ G, row v v.len ⊆ J := by
  obtain ⟨W₁,t₁,c₁,a₁⟩ := refine_side tiling sub split false
  obtain ⟨W₂,t₂,c₂,a₂⟩ := refine_side t₁ sub split true
  refine ⟨W₂,t₂,by omega,?_⟩
  intro v hv
  obtain ⟨w,hw,route₂,len₂,start₂,J,hJ,last⟩ := a₂ v hv
  obtain ⟨u,hu,route₁,len₁,start₁,I,hI,first⟩ := a₁ w hw
  refine ⟨u,hu,route₂.trans route₁,len₂.trans len₁,start₂.trans start₁,⟨I,hI,?_⟩,
    ⟨J,hJ,last⟩⟩
  rintro z ⟨x,hx,rfl⟩
  rw [route₂]
  exact first ⟨x,start₂ hx,rfl⟩

end Lax610153Proofs.MateRefine
