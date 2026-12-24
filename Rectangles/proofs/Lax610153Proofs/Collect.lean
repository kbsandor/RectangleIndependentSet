import Lax610153.Children
import Lax610153Proofs.TimePartition
import Lax610153Proofs.MotionSupport
import Lax610153Proofs.IndexedSum
import Lax610153Proofs.FitCuts
import Lax610153Proofs.MotionBoxes

/-!
# Collect the nonempty children of the time divisions
-/

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Sectors Lax610153.Groups Lax610153.Panels
open Lax610153.Atlas Lax610153.Arms Lax610153.Sweeps Lax610153.Fragments
open Lax610153.Slices Lax610153.Subdivision Lax610153.Children

private theorem interior_group_nonempty {C : Set Cell} (size : ∀ R ∈ C, proper R)
    (ne : (area C).Nonempty) : (interior (area C)).Nonempty := by
  obtain ⟨p, hp⟩ := ne
  obtain ⟨R, hR, _⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨x, xlo, xhi⟩ := exists_between (size R hR).1
  obtain ⟨y, ylo, yhi⟩ := exists_between (size R hR).2
  have point : (x, y) ∈ interior (boxSet R) := by
    rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨⟨xlo, xhi⟩, ylo, yhi⟩
  exact ⟨(x, y), interior_mono (fun z hz => Set.mem_iUnion₂.mpr ⟨R, hR, hz⟩) point⟩

private theorem armed_child_present {B : Cell} {A : Source B} {N : Layout B} {K : Set Cell} {s : Slot}
    {p : Child} (ready : Ready A N K s p) {w : Stroke} (hw : w ∈ p.arms) :
    p.m.region.Nonempty := by
  obtain ⟨he, tooth, x, bx, _⟩ := (ready.assigned hw).1
  have tip := tip_in_arm w.tip (arm_base_inside N.plan he tooth bx)
  have eventCut := fit_cut ready.valid (ready.fits w hw x bx) (p.m.time w)
  rw [if_pos rfl] at eventCut
  have inCut : ray w.tip 0 ∈ p.m.cutAt (p.m.time w) :=
    (show ray w.tip 0 ∈ arm w.tip x ∩ p.m.cutAt (p.m.time w) from eventCut.symm ▸ tip).2
  exact ⟨_, interior_subset ((motion_cuts ready.valid (p.m.time w)).2 inCut)⟩

theorem collect_children {B : Cell} {A : Source B} {N : Layout B} (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M)
    (divide : ∀ K ∈ N.U, ∀ I, Partition A N K I → ∀ s ∈ I, ∃ J, Division A N K s J) :
    Nonempty (Lax610153.Children.Family A N) := by
  classical
  let _ : Nonempty Child := ⟨⟨.flat true 0 1 0 0, ∅⟩⟩
  obtain ⟨I, partition, slots⟩ := time_partition keep marks
  let Y := {z : Set Cell × Slot | z.1 ∈ N.U ∧ z.2 ∈ I z.1}
  have pick (y : Set Cell × Slot) (hy : y ∈ Y) : ∃ J, Division A N y.1 y.2 J :=
    divide y.1 hy.1 _ (partition y.1 hy.1) y.2 hy.2
  choose! J dj using pick
  let X := {z : (Set Cell × Slot) × Child | z.1 ∈ Y ∧ z.2 ∈ J z.1}
  let Z := {z ∈ X | z.2.m.region.Nonempty}
  obtain ⟨xFin, xCount⟩ : X.Finite ∧ X.ncard ≤ 34 * Y.ncard :=
    indexed_const slots.1 J 34 (fun y hy => ⟨(dj y hy).finite, (dj y hy).count⟩)
  have zSub : Z ⊆ X := fun _ hz => hz.1
  have zFin := xFin.subset zSub
  have ready (z : (Set Cell × Slot) × Child) (hz : z ∈ Z) : Ready A N z.1.1 z.1.2 z.2 :=
    (dj z.1 hz.1.1).ready z.2 hz.1.2
  have boxChoice (z : (Set Cell × Slot) × Child) (hz : z ∈ Z) :
      ∃ C : Set Cell, C.Finite ∧ C.ncard ≤ 2 ∧ (∀ Q ∈ C, proper Q) ∧
        (interior (area C)).Nonempty ∧ area C = z.2.m.region := by
    obtain ⟨C, fin, two, proper, _, eq⟩ := motion_boxes (ready z hz).valid
    exact ⟨C, fin, two, proper, interior_group_nonempty proper (eq.symm ▸ hz.2), eq⟩
  choose! G boxes using boxChoice
  have apart : Z.PairwiseDisjoint (fun z => interior z.2.m.region) := by
    rintro ⟨⟨K, s⟩, p⟩ hp ⟨⟨Q, t⟩, q⟩ hq ne
    have hK : K ∈ N.U := hp.1.1.1
    have hQ : Q ∈ N.U := hq.1.1.1
    have hs : s ∈ I K := hp.1.1.2
    have ht : t ∈ I Q := hq.1.1.2
    have left := (ready _ hp).sub
    have right := (ready _ hq).sub
    by_cases eq : K = Q
    · subst Q
      by_cases st : s = t
      · subst t
        exact (dj (K, s) hp.1.1).apart hp.1.2 hq.1.2 (fun pq => ne (congrArg (Prod.mk (K, s)) pq))
      have first := ((partition K hK).ordered s hs).le
      have second := ((partition K hK).ordered t ht).le
      rcases (partition K hK).separate s hs t ht st with before | after
      · exact (part_apart (N.valid K hK) first before second).mono
          (interior_mono left) (interior_mono right)
      · exact (part_apart (N.valid K hK) second after first).symm.mono
          (interior_mono left) (interior_mono right)
    · have leftArea : (slice N K s).region ⊆ area K := by
        rw [← N.region K hK]
        exact (part_valid (N.valid K hK) ((partition K hK).ordered s hs).le).2
      have rightArea : (slice N Q t).region ⊆ area Q := by
        rw [← N.region Q hQ]
        exact (part_valid (N.valid Q hQ) ((partition Q hQ).ordered t ht).le).2
      exact (N.til.tiling.disjoint hK hQ eq).mono
        (interior_mono (left.trans leftArea)) (interior_mono (right.trans rightArea))
  have inject : Set.InjOn G Z := by
    intro i hi j hj eq
    by_contra ne
    obtain ⟨p, hp⟩ := (boxes i hi).2.2.2.1
    have first : p ∈ interior i.2.m.region := by
      rwa [← (boxes i hi).2.2.2.2]
    have second : p ∈ interior j.2.m.region := by
      rw [← (boxes j hj).2.2.2.2, ← eq]
      exact hp
    exact Set.disjoint_left.mp (apart hi hj ne) first second
  let U := G '' Z
  have inImage (C : Set Cell) (hc : C ∈ U) : ∃ z ∈ Z, G z = C := hc
  choose! back inverse using inImage
  have back_eq (z : (Set Cell × Slot) × Child) (hz : z ∈ Z) : back (G z) = z := by
    have h : G z ∈ U := Set.mem_image_of_mem G hz
    exact inject (inverse (G z) h).1 hz (inverse (G z) h).2
  refine ⟨{
    U := U
    host := fun C => (back C).1.1
    slot := fun C => (back C).1.2
    part := fun C => (back C).2
    finite := zFin.image G
    count := (Set.ncard_image_le zFin).trans ((Set.ncard_le_ncard zSub xFin).trans
      (xCount.trans (Nat.mul_le_mul_left 34 slots.2)))
    parent := fun C hc => (inverse C hc).1.1.1.1
    interval := fun C hc => (partition (back C).1.1 (inverse C hc).1.1.1.1).ordered
      (back C).1.2 (inverse C hc).1.1.1.2
    ready := fun C hc => ready (back C) (inverse C hc).1
    boxes := ?_
    cover := ?_
    apart := ?_
    retain := ?_
    runs := ?_ }⟩
  · intro C hc
    have got := boxes (back C) (inverse C hc).1
    rwa [(inverse C hc).2] at got
  · intro p hp
    obtain ⟨K, hK, pK⟩ := N.til.tiling.cover p hp
    rw [← (partition K hK).cover] at pK
    obtain ⟨s, hs, pS⟩ := Set.mem_iUnion₂.mp pK
    have hy : (K, s) ∈ Y := ⟨hK, hs⟩
    rw [← (dj (K, s) hy).cover] at pS
    obtain ⟨q, hq, pQ⟩ := Set.mem_iUnion₂.mp pS
    have hz : ((K, s), q) ∈ Z := ⟨⟨hy, hq⟩, ⟨p, pQ⟩⟩
    exact ⟨G ((K, s), q), Set.mem_image_of_mem G hz, (boxes _ hz).2.2.2.2.symm ▸ pQ⟩
  · intro C hc Q hq ne
    have already := apart (inverse C hc).1 (inverse Q hq).1 (fun eq =>
      ne ((inverse C hc).2.symm.trans ((congrArg G eq).trans (inverse Q hq).2)))
    change Disjoint (interior (back C).2.m.region) (interior (back Q).2.m.region) at already
    rw [← (boxes _ (inverse C hc).1).2.2.2.2, ← (boxes _ (inverse Q hq).1).2.2.2.2,
      (inverse C hc).2, (inverse Q hq).2] at already
    exact already
  · intro K hk w hw
    obtain ⟨s, hs, held⟩ := (partition K hk).events w hw
    have hy : (K, s) ∈ Y := ⟨hk, hs⟩
    obtain ⟨p, hp, arm⟩ := (dj (K, s) hy).retain w held
    have node : ((K, s), p) ∈ Z := ⟨⟨hy, hp⟩, armed_child_present ((dj (K, s) hy).ready p hp) arm⟩
    refine ⟨G ((K, s), p), Set.mem_image_of_mem G node, ?_⟩
    rw [back_eq _ node]
    exact ⟨rfl, arm⟩
  · intro C hc Q hq ne same i ai aj
    let x := back C
    let y := back Q
    change x.1.1 = y.1.1 at same
    change active N x.1.1 x.2 i at ai
    change active N y.1.1 y.2 i at aj
    rw [← same] at aj
    have hx : x ∈ Z := (inverse C hc).1
    have hy : y ∈ Z := (inverse Q hq).1
    have hk : x.1.1 ∈ N.U := hx.1.1.1
    have hs : x.1.2 ∈ I x.1.1 := hx.1.1.2
    have ht : y.1.2 ∈ I x.1.1 := same.symm ▸ hy.1.1.2
    apply (partition x.1.1 hk).separate _ hs _ ht
    intro sameSlot
    have eq : x.1 = y.1 := Prod.ext same sameSlot
    have eqChild := (dj x.1 hx.1.1).unique x.2 hx.1.2 y.2 (eq.symm ▸ hy.1.2) i ai aj
    have eqNode : x = y := Prod.ext eq eqChild
    exact ne ((inverse C hc).2.symm.trans ((congrArg G eqNode).trans (inverse Q hq).2))

end Lax610153Proofs
