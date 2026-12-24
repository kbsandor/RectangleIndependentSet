import Lax610153Proofs.CodedSchedule

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Bands Lax610153.Strips Lax610153.Predecessor
open Lax610153.Versions

theorem first_strip {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s}
    (h : Initial A r) (v : Fin m) :
    ∃ V, Lax610153.Strips.Tiling (states r) (r.U v) V ∧ (locations V).ncard = 1 := by
  let lo := r.R.lo ({B} : Set Cell)
  let hi := r.R.hi ({B} : Set Cell)
  have panel : ({B} : Set Cell) ∈ A.U := by
    rw [h.panel]
    exact Set.mem_singleton _
  have height : lo < hi := r.range.range _ panel
  have emptyPath (x : Tick) : complete (r.U v) 0 (fun _ => x) :=
    ⟨fun i hi => (Nat.not_lt_zero i hi).elim, h.idle v (other x), h.idle v x⟩
  have selected : ∃ bit : Bool, chosen 0 (fun _ => (({B}, lo), bit)) := by
    let rep : Tick := (({B}, lo), false)
    rcases choose_orientation (r.version v) (fun x y edge => (h.idle v x y edge).elim)
        (emptyPath rep) with forward | reverse
    · exact ⟨false, forward⟩
    · exact ⟨true, reverse⟩
  obtain ⟨bit, choice⟩ := selected
  let I : Set Tick := {x | x.1.1 = {B} ∧ x.2 = bit ∧ time x ∈ Set.Icc lo hi}
  have band : Band I := by
    refine ⟨⟨(({B}, lo), bit), rfl, rfl, le_rfl, height.le⟩, ?_, ?_⟩
    · intro x hx y hy
      exact ⟨hx.1.trans hy.1.symm, hx.2.1.trans hy.2.1.symm⟩
    · intro x hx y hy z same xz zy
      exact ⟨same.1.symm.trans hx.1, same.2.symm.trans hx.2.1,
        hx.2.2.1.trans xz, zy.trans hy.2.2.2⟩
  let u : Strip := ⟨I, 0, fun x _ => x⟩
  have row_eq (i : ℕ) : row u i = I := by simp [row, u]
  have valid : Lax610153.Strips.Path (r.U v) u := by
    refine ⟨fun _ _ => rfl, fun x _ => emptyPath x, ?_, ?_, ?_⟩
    · intro x hx
      have same : ∀ i ≤ 0, sameCopy (({B}, lo), bit) (u.route x i) :=
        fun _ _ => ⟨hx.1.symm, hx.2.1.symm⟩
      exact (chosen_congr same).mp choice
    · intro i _
      rw [row_eq]
      exact band
    · exact fun _ _ => ⟨id, id_clock, fun _ _ => rfl⟩
  have loc : locations ({u} : Set Strip) = {(u, 0)} := by
    ext ⟨w, i⟩
    simp only [locations, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, le⟩
      exact ⟨rfl, Nat.eq_zero_of_le_zero le⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, le_rfl⟩
  refine ⟨{u}, ?_, by rw [loc, Set.ncard_singleton]⟩
  refine ⟨Set.finite_singleton _, ?_, ?_, ?_, by rw [loc]; exact Set.finite_singleton _⟩
  · intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact valid
  · intro w hw i _ x hx
    obtain rfl := Set.mem_singleton_iff.mp hw
    rw [row_eq] at hx
    refine ⟨hx.1.symm ▸ panel, ?_⟩
    rw [hx.1]
    exact hx.2.2
  · intro z hz
    have inPanel : z.1.1 ∈ A.U := hz.1
    rw [h.panel] at inPanel
    have box := Set.mem_singleton_iff.mp inPanel
    have ztime : time z ∈ Set.Icc lo hi := by
      simpa only [lo, hi, ← box] using hz.2
    let x : Tick := (({B}, time z), bit)
    have inside : x ∈ I := ⟨rfl, rfl, ztime⟩
    refine ⟨(u, 0), ⟨?_, x, inside, Prod.ext box.symm rfl⟩, ?_⟩
    · rw [loc]
      exact Set.mem_singleton _
    · intro p hp
      exact Set.mem_singleton_iff.mp (loc ▸ hp.1)

end Lax610153Proofs
