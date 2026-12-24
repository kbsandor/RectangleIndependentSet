import Lax610153Proofs.MateReturn
import Lax610153Proofs.FiniteCore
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

open Lax610153.Trimming

/-- The stored part may be empty. Only nonempty parts are placed on the ring list. -/
structure Core (S : Strip) (Q : Lax610153.Walks.System) (C : Cycle s)
    (J : Set (Set Tick)) : Prop where
  sub : C.base ⊆ S.start
  len : C.len = S.len+1
  rows : ∀ i x, C.row i x = S.route x i
  reg : C.base.Nonempty → Regular C
  step : ∀ x ∈ C.base, ∀ y ∈ C.base, time y = C.h (time x) → Q (S.route x S.len) (other y)
  outgoing : ∀ x ∈ C.base, ∃ y ∈ S.start, Q (S.route x S.len) (other y)
  incoming : ∀ y ∈ C.base, ∃ x ∈ S.start, Q (S.route x S.len) (other y)
  finite : J.Finite
  count : J.ncard ≤ 2*s+4
  tests : ∀ K ∈ J, Band K ∧ K ⊆ S.start
  fringe : ∀ x y, returnsTo S Q x y → x ∉ C.base → ∃ K ∈ J, x ∈ K ∧ y ∉ K

def saved (S : Strip) (C : Cycle s) (x y : Tick) :=
  (x ∉ C.base ∧ y ∉ C.base) ∨ guard C (S.route x S.len) (other y)

def portion (S : Strip) (I : Set ℝ) := S.start ∩ time ⁻¹' I

theorem portion_band (p : Lax610153.Strips.Path P S) {I : Set ℝ} (int : I.OrdConnected)
    (ne : (portion S I).Nonempty) : Band (portion S I) := by
  have b := start_band p
  exact ⟨ne,fun _ hx _ hy => b.fixed _ hx.1 _ hy.1,
    fun _ hx _ hy z copy le ge => ⟨b.between _ hx.1 _ hy.1 z copy le ge,
      int.out hx.2 hy.2 ⟨le,ge⟩⟩⟩

variable {ι : Type} 
/-- Apply the finite cut to the actual sample on a single return chart. -/
theorem one_core (til : Tiling D P W) (hu : S ∈ W) (hs : 0 < s)
    {h : ℝ ≃o ℝ} (read : readsAll S Q h) (V : Finset ι) (a : ι → Tick) :
    ∃ C : Cycle s, ∃ J, Core S Q C J ∧
      ∃ bad : Finset ι, bad ⊆ V ∧ s*bad.card ≤ V.card ∧
        ∀ i ∈ V, i ∉ bad → ∀ y, returnsTo S Q (a i) y → saved S C (a i) y := by
  have p := til.valid S hu
  let I := span S h
  have int := span_interval p h
  obtain ⟨n,num,t,loss,Y,fin,count,bands,sep⟩ :=
    finite_return_subdivision (h := h) int hs V (fun i => time (a i))
  let U := whole h n t I
  let C : Cycle s := ⟨portion S U,S.len+1,fun i x => S.route x i,h,n,t⟩
  let X := {j ∈ Y | (portion S j).Nonempty}
  let J := portion S '' X
  have xf : X.Finite := fin.sep _
  have inc : C.base ⊆ S.start := fun _ hx => hx.1
  have mem (x : Tick) (hx : x ∈ C.base) : time x ∈ U := hx.2
  have spanU : U ⊆ I ∩ h '' I := whole_subset h n t I
  have times : time '' C.base = U := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact mem x hx
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := (spanU hz).1.1
      exact ⟨x,⟨hx,hz⟩,rfl⟩
  have regular (ne : C.base.Nonempty) : Regular C := by
    refine ⟨portion_band p (whole_interval num hs t int) ne, Nat.succ_pos _, ?_, ?_, num, ?_⟩
    · intro i hi
      have le : i ≤ S.len := Nat.le_of_lt_succ hi
      obtain ⟨c,clk,rd⟩ := p.transport i le
      exact ⟨fun x hx y hy => (p.interval i le).fixed _ ⟨x,inc hx,rfl⟩ _ ⟨y,inc hy,rfl⟩,
        c,clk,fun x hx => rd x (inc hx)⟩
    · intro i hi j hj x hx y hy eq
      exact (coord_eq til hu hu (inc hx) (inc hy) (Nat.le_of_lt_succ hi)
        (Nat.le_of_lt_succ hj) eq).2
    · rw [times]
      intro z hz w hw
      change block h n s t w ⊆ I ∩ h '' I
      rw [← (block_partition_at t z).2 w hw]
      exact hz
  have spanIn {x y : Tick} (e : returnsTo S Q x y) : time x ∈ I := by
    refine ⟨⟨x,e.1,rfl⟩,y,e.2.1,?_⟩
    exact ((read _ e.1 _ e.2.1).mp e.2.2).symm
  refine ⟨C,J,⟨inc,rfl,fun _ _ => rfl,regular,?_,?_,?_,xf.image _,
    (Set.ncard_image_le xf).trans ((Set.ncard_le_ncard (Set.sep_subset _ _) fin).trans count),
    ?_,?_⟩,V.filter (fun i => h (time (a i)) ∉ block h n s t (time (a i))),
    Finset.filter_subset _ _,loss,?_⟩
  · intro x hx y hy eq
    exact (read _ (inc hx) _ (inc hy)).mpr eq.symm
  · intro x hx
    obtain ⟨y,hy,eq⟩ := (spanU (mem x hx)).1.2
    exact ⟨y,hy,(read _ (inc hx) _ hy).mpr eq.symm⟩
  · intro y hy
    obtain ⟨z,hz,eq⟩ := (spanU (mem y hy)).2
    obtain ⟨x,hx,rfl⟩ := hz.1
    exact ⟨x,hx,(read _ hx _ (inc hy)).mpr eq⟩
  · rintro _ ⟨j,⟨hj,ne⟩,rfl⟩
    exact ⟨portion_band p (bands _ hj) ne,fun _ hx => hx.1⟩
  · intro x y e out
    obtain ⟨j,hj,xj,yj⟩ := sep _ (spanIn e) (fun u => out ⟨e.1,u⟩)
    rw [(read _ e.1 _ e.2.1).mp e.2.2] at yj
    exact ⟨portion S j,⟨j,⟨hj,x,e.1,xj⟩,rfl⟩,⟨e.1,xj⟩,fun hy => yj hy.2⟩
  · intro i hi good y e
    have meet : h (time (a i)) ∈ block h n s t (time (a i)) := by
      by_contra lost
      exact good (Finset.mem_filter.mpr ⟨hi,lost⟩)
    have eq := (read _ e.1 _ e.2.1).mp e.2.2
    have both : time (a i) ∈ U ↔ time y ∈ U := by
      simp only [U, whole, Set.mem_ofPred_eq,← eq,← (block_partition_at t _).2 _ meet]
    by_cases yes : time (a i) ∈ U
    · right
      have ax : a i ∈ C.base := ⟨e.1,yes⟩
      have ay : y ∈ C.base := ⟨e.2.1,both.mp yes⟩
      rw [eq] at meet
      refine ⟨_,⟨_,ax,rfl⟩,Or.inl ⟨_,⟨ax,(block_partition_at t _).1⟩,
        S.len,lt_add_one _,_,⟨ay,meet⟩,0,Nat.succ_pos _,Or.inr ⟨rfl,eq.symm,rfl⟩,rfl,?_⟩⟩
      exact congrArg other (p.beginAt y e.2.1)
    · exact Or.inl ⟨fun hx => yes hx.2,fun hy => yes (both.mpr hy.2)⟩

end Lax610153Proofs.MateRound
