import Lax610153Proofs.CombInvariant
import Mathlib.Topology.Homeomorph.Lemmas

namespace Lax610153Proofs
open Lax610153.Spines Lax610153.Combs Lax610153.Ranking Lax610153.Definitions

variable {ι : Type} {S : ι → Segment} {A : Finset ι} {B : Box ℝ}
  {q q' : State ι} {G : Choice} {g : Rules ι} {d k : ℕ} {l r y : ℝ}

variable {s : Segment}

/-- Either closed endpoint of an admissible spine is off all free segments. -/
theorem endpoints_free (hs : Admissible S q.free B q.combs G l r y)
    (i : ι) (hi : i ∈ q.free) : (l, y) ∉ points (S i) ∧ (r, y) ∉ points (S i) := by
  have strict (x : ℝ) (hx : x ∈ Set.Icc l r) (hp : (x, y) ∈ points (S i)) :
      x ∈ Set.Ioo l r := by
    have hm : i ∈ hits S q.free l r y := mem_hits.mpr ⟨hi, x, hx, hp⟩
    rw [hs.transverse] at hm
    have hc := (mem_crossings.mp hm).2
    rw [points, if_pos hc.1] at hp
    have e : x = (S i).level := hp.1
    exact e.symm ▸ hc.2.1
  exact ⟨fun hp => (lt_irrefl l) (strict l ⟨le_rfl, hs.length_pos.le⟩ hp).1,
    fun hp => (lt_irrefl r) (strict r ⟨hs.length_pos.le, le_rfl⟩ hp).2⟩

theorem horizontal_contacts (S : ι → Segment) (A : Finset ι) (h : s.vertical = false) :
    contacts S A s = hits S A s.lo s.hi s.level := by
  classical
  ext i
  rw [contacts, Finset.mem_filter, mem_hits, points, if_neg (by simp [h])]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨x, z⟩, ⟨hx, hz⟩, hp⟩
    have e : z = s.level := hz
    exact ⟨x, hx, e ▸ hp⟩
  · rintro ⟨x, hx, hp⟩
    exact ⟨(x, s.level), ⟨hx, rfl⟩, hp⟩

theorem vertical_contacts (S : ι → Segment) (A : Finset ι) (h : s.vertical = true) :
    contacts S A s = hits (turn ∘ S) A s.lo s.hi s.level := by
  classical
  ext i
  rw [contacts, Finset.mem_filter, mem_hits, points, if_pos h]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨z, x⟩, ⟨hz, hx⟩, hp⟩
    have e : z = s.level := hz
    subst z
    exact ⟨x, hx, (turn_points _ _).mpr hp⟩
  · rintro ⟨x, hx, hp⟩
    exact ⟨(s.level, x), ⟨rfl, hx⟩, (turn_points _ _).mp hp⟩

theorem flip_components {Z : Region} (hk : AtMostComponents Z k) :
    AtMostComponents (Prod.swap ⁻¹' Z) k := by
  classical
  obtain ⟨C, size, cover⟩ := hk
  let f : Point ≃ₜ Point := Homeomorph.prodComm ℝ ℝ
  have he : Prod.swap ⁻¹' Z = f '' Z := by
    ext p
    exact ⟨fun hp => ⟨p.swap, hp, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx⟩
  rw [he]
  refine ⟨C.image (fun K => f '' K), Finset.card_image_le.trans size, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← f.image_connectedComponentIn hx]
  exact Finset.mem_image_of_mem (fun K => f '' K) (cover x hx)

theorem vertical_components (hv : s.vertical = true)
    (hk : AtMostComponents (q.combs ∩ points s) k) :
    AtMostComponents ((flipState q).combs ∩ trace s.lo s.hi s.level) k := by
  have he : (flipState q).combs ∩ trace s.lo s.hi s.level =
      Prod.swap ⁻¹' (q.combs ∩ points s) := by
    ext ⟨x, y⟩
    simp [flipState, points, hv, trace, and_comm]
  rw [he]
  exact flip_components hk

end Lax610153Proofs
