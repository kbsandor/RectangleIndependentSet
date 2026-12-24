import Lax610153Proofs.OmissionBands
import Lax610153Proofs.RandomMate

namespace Lax610153Proofs.MateRound
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Groups Lax610153.Predecessor Lax610153.Bands
open Lax610153.Versions Lax610153.Strips Lax610153.BandMaps
open Lax610153.RandomMate
open scoped Classical
variable {B : Cell} {A : Source B} {m s z : ℕ} {r : Record A m s}
variable {P Q : Lax610153.Walks.System} {W : Set Strip}

theorem end_overlay (r : Record A m s)
    (E : Set (Set Tick)) (ef : E.Finite)
    (basic : ∀ I ∈ E, Band I ∧ I ⊆ states r) :
    ∃ G, Split (states r) G ∧ G.ncard ≤ 24*E.ncard+6*A.U.ncard ∧
      ∀ x y, constantOn G x y →
        ∀ J ∈ E, (x ∈ J ↔ y ∈ J) ∧ (other x ∈ J ↔ other y ∈ J) := by
  choose! origin memOrigin using fun J (hj : J ∈ E) => (basic J hj).1.nonempty
  let panel (J : Set Tick) := (origin J).1.1
  let W (J : Set Tick) := time '' J
  have spans (J : Set Tick) (hj : J ∈ E) : (W J).Nonempty ∧ (W J).OrdConnected ∧
      W J ⊆ Set.Icc (r.R.lo (panel J)) (r.R.hi (panel J)) := by
    have b := basic J hj
    refine ⟨b.1.nonempty.image _, time_band b.1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have eq : t.1.1 = panel J := (b.1.fixed t ht (origin J) (memOrigin J hj)).1
    exact eq ▸ (b.2 ht).2
  obtain ⟨G, split, size, stationary⟩ := test_bands r E ef panel W spans
  have stable {I : Set Tick} (hI : I ∈ G) {x y : Tick} (hx : x ∈ I) (hy : y ∈ I)
      {J : Set Tick} (hj : J ∈ E) {u v : Tick} (xu : u.1 = x.1) (yv : v.1 = y.1)
      (uv : sameCopy u v) : u ∈ J ↔ v ∈ J := by
    have step {x y u v : Tick} (hx : x ∈ I) (hy : y ∈ I)
        (xu : u.1 = x.1) (yv : v.1 = y.1) (same : sameCopy u v) (hu : u ∈ J) : v ∈ J := by
      have b := (basic J hj).1
      have axis : u.1.1 = panel J := (b.fixed u hu (origin J) (memOrigin J hj)).1
      have eqX : time u = time x := congrArg Prod.snd xu
      have eqY : time v = time y := congrArg Prod.snd yv
      have tx : time x ∈ W J := eqX ▸ Set.mem_image_of_mem time hu
      have ty := (stationary I hI x hx y hy J hj ((congrArg Prod.fst xu).symm.trans axis)).mp tx
      exact from_time b hu same (eqY.symm ▸ ty)
    exact ⟨step hx hy xu yv uv, step hy hx yv xu ⟨uv.1.symm, uv.2.symm⟩⟩
  refine ⟨G,split,size,?_⟩
  rintro x y ⟨I,hI,hx,hy⟩ J hJ
  have xy := (split.band I hI).fixed _ hx _ hy
  exact ⟨stable hI hx hy hJ rfl rfl xy,
    stable hI hx hy hJ rfl rfl ⟨xy.1,congrArg Bool.not xy.2⟩⟩

def port (u : Strip) (x : Tick) (side : Bool) : Tick :=
  if side then u.route x u.len else other (u.route x 0)

def chosen (W : Set Strip) (f : Strip → Bool) (x : Tick) :=
  ∃ u ∈ W, ∃ t ∈ u.start, x = port u t (f u)

def selected (W : Set Strip) (f : Strip → Bool) (x y : Tick) :=
  chosen W f x ∧ chosen W f y

def separated (W : Set Strip) (x y : Tick) :=
  ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ ∃ l r : Bool, (∃ t ∈ u.start, x = port u t l) ∧
    ∃ t ∈ v.start, y = port v t r

/-- A single choice on whole strips, simultaneously across unrelated returns
and links between different strips. A strip can occur at many events. -/
theorem choose_ends {ι : Type} (V : Finset ι) (a b : ι → Tick) (fin : W.Finite)
    (apart : ∀ i ∈ V, separated W (a i) (b i)) :
    ∃ f, V.card ≤ 4 * (V.filter (fun i => selected W f (a i) (b i))).card := by
  let _ := fin.fintype
  have existsPair (i : ↥V) : ∃ p : Pair ↥W,
      (∃ t ∈ p.left.val.start, a i = port p.left.val t p.leftEnd) ∧
      ∃ t ∈ p.right.val.start, b i = port p.right.val t p.rightEnd := by
    obtain ⟨u,hu,v,hv,ne,l,r,left,right⟩ := apart i i.property
    exact ⟨⟨⟨u,hu⟩,⟨v,hv⟩,l,r,fun eq => ne (congrArg Subtype.val eq)⟩,left,right⟩
  choose p left right using existsPair
  obtain ⟨g,quarter⟩ := random_mate Finset.univ p
  let f := fun u => if h : u ∈ W then g ⟨u,h⟩ else false
  have agree (u : ↥W) : f u = g u := by simp [f,u.property]
  rw [Finset.card_univ,Fintype.card_coe] at quarter
  refine ⟨f,quarter.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro i hi
  obtain ⟨l,hl,al⟩ := left i
  obtain ⟨t,ht,bt⟩ := right i
  have hit := (Finset.mem_filter.mp hi).2
  refine Finset.mem_filter.mpr ⟨i.property,⟨_,(p i).left.property,l,hl,?_⟩,
    ⟨_,(p i).right.property,t,ht,?_⟩⟩
  · rw [agree,hit.1]
    exact al
  · rw [agree,hit.2]
    exact bt

theorem chosen_bands {D : Set Tick} (inside : D ⊆ states r) (til : Tiling D P W) (f : Strip → Bool) :
    ∃ G, Split (states r) G ∧ G.ncard ≤ 24*W.ncard+6*A.U.ncard ∧
      ∀ x y, constantOn G x y →
        (chosen W f x ↔ chosen W f y) ∧ (chosen W f (other x) ↔ chosen W f (other y)) := by
  let endSet := fun u : Strip => if f u then row u u.len else other '' (row u 0)
  have eq (u : Strip) (x : Tick) :
      x ∈ endSet u ↔ ∃ t ∈ u.start, x = port u t (f u) := by
    cases h : f u <;> simp only [endSet,h,Bool.false_eq_true,↓reduceIte,row,Set.mem_image,port]
    · constructor
      · rintro ⟨z,⟨t,ht,rfl⟩,rfl⟩
        exact ⟨t,ht,rfl⟩
      · rintro ⟨t,ht,rfl⟩
        exact ⟨_,⟨t,ht,rfl⟩,rfl⟩
    · exact exists_congr fun t => and_congr_right fun _ => eq_comm
  have ok (J : Set Tick) (hJ : J ∈ endSet '' W) : Band J ∧ J ⊆ states r := by
    obtain ⟨u,hu,rfl⟩ := hJ
    unfold endSet
    split
    · exact ⟨(til.valid u hu).interval _ le_rfl,(til.inside u hu _ le_rfl).trans inside⟩
    · refine ⟨flip_band ((til.valid u hu).interval 0 (Nat.zero_le _)),?_⟩
      rintro _ ⟨t,ht,rfl⟩
      have := inside (til.inside u hu 0 (Nat.zero_le _) ht)
      exact this
  obtain ⟨G,parts,count,same⟩ := end_overlay r _ (til.finite.image endSet) ok
  refine ⟨G,parts,count.trans (Nat.add_le_add (Nat.mul_le_mul_left _
     (Set.ncard_image_le til.finite)) le_rfl),?_⟩
  intro x y xy
  have desc (z : Tick) : chosen W f z ↔ ∃ u ∈ W, z ∈ endSet u := by
    simp only [chosen,eq]
  rw [desc,desc,desc,desc]
  constructor
  · exact exists_congr fun u => and_congr_right fun hu => (same _ _ xy _ (Set.mem_image_of_mem _ hu)).1
  · exact exists_congr fun u => and_congr_right fun hu => (same _ _ xy _ (Set.mem_image_of_mem _ hu)).2

theorem pair_test (pair : Paired Q) {ok : Tick → Tick → Prop}
    (swap : ∀ x y, ok x y → ok y x) : Paired (fun x y => Q x y ∧ ok x y) :=
  ⟨fun x y h => ⟨pair.reverse x y h.1,swap x y h.2⟩,
    ⟨fun x y z h k => pair.matching.1 x y z h.1 k.1,
      fun x y z h k => pair.matching.2 x y z h.1 k.1⟩,
    fun x h => pair.different x h.1⟩

/-- Each new relation is cut only by the endpoint bands and the pending graph.
The bound has no factor for the length of a transferred path. -/
theorem selection_cost {D : Set Tick} (inside : D ⊆ states r) (til : Tiling D P W) (pair : Paired Q)
    (sub : ∀ x y, Q x y → r.P x y) (cost : domainCost Q z) (f : Strip → Bool) :
    let K := 2*((24*(z+2*r.D.ncard)+6*A.U.ncard) + (24*W.ncard+6*A.U.ncard))
    let pick := fun x y => Q x y ∧ selected W f x y
    let rest := fun x y => Q x y ∧ ¬selected W f x y
    Paired pick ∧ Paired rest ∧ domainCost pick K ∧ domainCost rest K := by
  intro K pick rest
  obtain ⟨G,parts,size,agree⟩ := chosen_bands inside til f
  obtain ⟨Y,chart,price⟩ := chart_by_cost r sub cost
  have bound : 2*(Y.ncard + G.ncard) ≤ K := Nat.mul_le_mul_left 2 (Nat.add_le_add price size)
  have same (x y a b : Tick) (_ : Q x a) (_ : Q y b) (xy : constantOn G x y)
      (ab : constantOn G (other a) (other b)) : selected W f x a ↔ selected W f y b := by
    have ab' := (agree _ _ ab).2
    simp only [other_other] at ab'
    exact and_congr (agree _ _ xy).1 ab'
  refine ⟨pair_test pair (fun _ _ h => ⟨h.2,h.1⟩),pair_test pair (fun _ _ h e => h ⟨e.2,e.1⟩),?_,?_⟩
  · obtain ⟨J,fin,cnt,bands,domEq⟩ := decision_bands r pair sub chart parts same
    exact ⟨J,fin,cnt.trans bound,bands,domEq⟩
  · obtain ⟨J,fin,cnt,bands,domEq⟩ := decision_bands r pair sub chart parts
      (ok := fun x y => ¬selected W f x y) (fun x y a b e d xy ab => not_congr (same x y a b e d xy ab))
    exact ⟨J,fin,cnt.trans bound,bands,domEq⟩

end Lax610153Proofs.MateRound
