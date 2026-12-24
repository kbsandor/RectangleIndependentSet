import Lax610153.Extensions
import Mathlib.Tactic.Linarith

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Combs Lax610153.Regions Lax610153.Extensions

variable {B : Box ℝ} {D : Set Rod} {E : Set Stroke} {e f : Tip} {w : Stroke}

private theorem tip_coords (e : Tip) :
    (ray e 0).1 ∈ heights (turn e.rod.bar) ∧ (ray e 0).2 ∈ heights e.rod.bar := by
  cases hv : e.rod.bar.vertical <;> cases hh : e.high <;>
    simp [heights, turn, ray, along, position, hv, hh]

theorem along_injective (s : Segment) : Function.Injective (along s) := by
  intro x y h
  cases hv : s.vertical <;> simpa [along, hv] using h

theorem along_mem {s : Segment} {x : ℝ} : along s x ∈ points s ↔ x ∈ Set.Icc s.lo s.hi := by
  cases hv : s.vertical <;> simp [along, points, trace, hv]

theorem no_parallel {s t : Segment} (hs : Separate s t)
    (h : s.vertical = t.vertical) (x y : ℝ) : along s x ≠ along t y := by
  intro eq
  cases hv : s.vertical
  · have ht := h.symm.trans hv
    have e : s.level = t.level := by simpa [along, hv, ht] using congrArg Prod.snd eq
    exact Set.disjoint_left.mp hs.1 (show s.level ∈ heights s by simp [heights, hv])
      (by simp [heights, ht, e])
  · have ht := h.symm.trans hv
    have e : s.level = t.level := by simpa [along, hv, ht] using congrArg Prod.fst eq
    exact Set.disjoint_left.mp hs.2
      (show s.level ∈ heights (turn s) by simp [heights, turn, hv])
      (by simp [heights, turn, ht, e])

/-- Even the entire previous ray cannot pass through another starting
point. Opposite ends of a single rod need a separate direction check. -/
theorem ray_misses_tip (h : Diagram B D) (he : e ∈ tips D) (hf : f ∈ tips D)
    (hne : e ≠ f) {u : ℝ} (hu : 0 ≤ u) : ray e u ≠ ray f 0 := by
  intro eq
  by_cases same : e.rod = f.rod
  · obtain ⟨i, a⟩ := e
    obtain ⟨j, b⟩ := f
    change i = j at same
    subst j
    have ht := along_injective i.bar eq
    cases a <;> cases b <;> simp [position] at ht hne <;> linarith [i.bar.length_pos]
  · have sep := h.generic e.rod he f.rod hf same
    have cf := tip_coords f
    rw [← eq] at cf
    cases hv : e.rod.bar.vertical
    · exact Set.disjoint_left.mp sep.1
        (show (ray e u).2 ∈ heights e.rod.bar by simp [ray, along, heights, hv]) cf.2
    · exact Set.disjoint_left.mp sep.2
        (show (ray e u).1 ∈ heights (turn e.rod.bar) by simp [ray, along, heights, turn, hv]) cf.1

private theorem outside_base (e : Tip) {t : ℝ} (ht : 0 ≤ t) :
    position e t ∉ Set.Ioo e.rod.bar.lo e.rod.bar.hi := by
  intro inside
  cases hh : e.high <;> simp [position, hh] at inside <;> linarith

/-- A different rod in the same comb is either parallel on another
line or passes through the interior of the emitting rod. Its entire
supporting line, including both extensions, misses this outward ray. -/
theorem ray_misses_sibling (h : Diagram B D) (he : e ∈ tips D)
    {j : Rod} (hj : j ∈ D) (same : e.rod.label = j.label) (diff : e.rod ≠ j)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : ray e t ≠ along j.bar x := by
  by_cases hv : e.rod.bar.vertical = j.bar.vertical
  · exact no_parallel (h.generic e.rod he j hj diff) hv _ _
  have hb := h.base e.rod he j hj same hv
  intro eq
  have hx : position e t = j.bar.level := by
    cases ha : e.rod.bar.vertical <;> cases hb' : j.bar.vertical <;>
      simp [ray, along, ha, hb'] at eq hv
    · exact eq.1
    · exact eq.2
  exact outside_base e ht (hx.symm ▸ hb)

theorem on_rod {s : Segment} {p : Point} (hp : p ∈ points s) :
    ∃ x ∈ Set.Icc s.lo s.hi, along s x = p := by
  obtain ⟨x,y⟩ := p
  cases hv : s.vertical
  · simp [points, trace, hv] at hp
    exact ⟨x, hp.1, by simp [along, hv, hp.2]⟩
  · simp [points, hv] at hp
    exact ⟨y, hp.2, by simp [along, hv, hp.1]⟩

theorem no_self_hit (h : Diagram B D) (he : e ∈ tips D) {t : ℝ} (ht : 0 < t) :
    ray e t ∉ drawing {i ∈ D | i.label = e.rod.label} := by
  intro hit
  obtain ⟨i, ⟨hi, hi'⟩, hp⟩ := Set.mem_iUnion₂.mp hit
  by_cases eq : e.rod = i
  · subst i
    have hx := along_mem.mp hp
    cases hh : e.high <;> simp [position, hh] at hx <;> linarith
  · obtain ⟨x, _, eqx⟩ := on_rod hp
    exact ray_misses_sibling h he hi hi'.symm eq ht.le x eqx.symm

theorem same_label_rays_apart (h : Diagram B D) (he : e ∈ tips D) (hf : f ∈ tips D)
    (same : e.rod.label = f.rod.label) (ne : e ≠ f) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ray e t ≠ ray f u := by
  by_cases eq : e.rod = f.rod
  · obtain ⟨i,a⟩ := e
    obtain ⟨j,b⟩ := f
    change i = j at eq
    subst j
    intro hp
    have hx := along_injective i.bar hp
    cases a <;> cases b <;> simp [position] at hx ne <;> linarith [i.bar.length_pos]
  · exact ray_misses_sibling h he hf same eq ht _

end Lax610153Proofs
