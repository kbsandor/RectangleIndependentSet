import Lax610153.Ports
import Lax610153Proofs.TouchCorner

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups
open Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels
open Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports

private theorem face_bank {R : Cell} {i : Rod} {x : ℝ} {a : Bool}
    (size : proper R) (side : if a then positive i R else negative i R)
    (face : Faces R i) (hx : x ∈ spanOf R i.bar.vertical) :
    BankTile R (along i.bar x) i.bar.vertical a := by
  obtain ⟨b, hb⟩ := face
  let I := normalAxis R i.bar.vertical
  have length : I.lo < I.hi := by
    cases h : i.bar.vertical
    · simpa [I, normalAxis, h] using size.2
    · simpa [I, normalAxis, h] using size.1
  have same : b = a := by
    cases a
    · change negative i R at side
      have test := (corner_bank size (false, false) i.bar.vertical).1
      have h := side _ test
      have val : coord (corner R (false, false)) i.bar.vertical = I.hi := by
        cases h : i.bar.vertical <;> simp [coord, corner, edge, I, normalAxis, h]
      rw [val] at h
      cases b
      · rfl
      · change I.lo = i.bar.level at hb
        exact (length.not_ge (h.trans_eq hb.symm)).elim
    · change positive i R at side
      have test := (corner_bank size (true, true) i.bar.vertical).1
      have h := side _ test
      have val : coord (corner R (true, true)) i.bar.vertical = I.lo := by
        cases h : i.bar.vertical <;> simp [coord, corner, edge, I, normalAxis, h]
      rw [val] at h
      cases b
      · change I.hi = i.bar.level at hb
        exact (length.not_ge (hb.trans_le h)).elim
      · rfl
  subst b
  have normal : i.bar.level ∈ Set.Icc I.lo I.hi := by
    change edge I a = i.bar.level at hb
    rw [← hb]
    cases a <;> simp [edge, length.le]
  have support : coord (along i.bar x) i.bar.vertical = i.bar.level := by
    cases h : i.bar.vertical <;> simp [coord, along, h]
  refine ⟨?_, hb.trans support.symm⟩
  cases h : i.bar.vertical
  · simp only [along, h, Bool.false_eq_true, if_false, boxSet, Set.mem_prod]
    exact ⟨by simpa [spanOf, normalAxis, h] using hx, by simpa [I, normalAxis, h] using normal⟩
  · simp only [along, h, if_true, boxSet, Set.mem_prod]
    exact ⟨by simpa [I, normalAxis, h] using normal, by simpa [spanOf, normalAxis, h] using hx⟩

/-- Distinct tile groups on the same bank of a spine can share port
endpoints, but their port interiors are disjoint. -/
theorem ports_apart {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
    {L : Cell → Labels} {C K : Set Cell} {i : Rod} (c : Plan B D M E F L)
    (cc : C ⊆ (F : Set Cell)) (ck : K ⊆ (F : Set Cell)) (apart : Disjoint C K)
    (same : ((∀ R ∈ C, positive i R) ∧ (∀ Q ∈ K, positive i Q)) ∨
      ((∀ R ∈ C, negative i R) ∧ (∀ Q ∈ K, negative i Q))) :
    Disjoint (interior (port C i)) (interior (port K i)) := by
  apply Set.disjoint_left.mpr
  intro z zc zk
  let X : Set ℝ := (fun p : Cell × Dir => coord (corner p.1 p.2) (!i.bar.vertical)) ''
    ((F : Set Cell) ×ˢ Set.univ)
  have finite : X.Finite := (F.finite_toSet.prod Set.finite_univ).image _
  have dense : Dense Xᶜ := by
    simpa [Set.sdiff_eq] using dense_univ.sdiff_finite finite
  obtain ⟨x, avoid, xc, xk⟩ := dense.exists_mem_open (isOpen_interior.inter isOpen_interior)
    ⟨z, zc, zk⟩
  obtain ⟨R, rC, rFace, rx⟩ := interior_subset xc
  obtain ⟨Q, qK, qFace, qx⟩ := interior_subset xk
  have rF := cc rC
  have qF := ck qK
  have ne : R ≠ Q := fun eq => Set.disjoint_left.mp apart rC (eq.symm ▸ qK)
  have rsize := ((c.tiles R).mp rF).size
  have qsize := ((c.tiles Q).mp qF).size
  have corner_hit : ∃ d, corner R d = along i.bar x := by
    rcases same with ⟨rpos, qpos⟩ | ⟨rneg, qneg⟩
    · exact (bank_corners c rF qF ne
        (face_bank (a := true) rsize (rpos R rC) rFace rx)
        (face_bank (a := true) qsize (qpos Q qK) qFace qx)).1
    · exact (bank_corners c rF qF ne
        (face_bank (a := false) rsize (rneg R rC) rFace rx)
        (face_bank (a := false) qsize (qneg Q qK) qFace qx)).1
  obtain ⟨d, hd⟩ := corner_hit
  apply avoid
  refine ⟨(R, d), ⟨rF, Set.mem_univ _⟩, ?_⟩
  change coord (corner R d) (!i.bar.vertical) = x
  rw [hd]
  cases h : i.bar.vertical <;> simp [coord, along, h]

end Lax610153Proofs
