import Lax610153.Bands

namespace Lax610153Proofs
open Lax610153.Bands Lax610153.TimeRanges Lax610153.Orientation Lax610153.Schedules

variable {I : Set Tick} {f : Tick → Tick} {c : ℝ → ℝ}

private theorem tick_eq_of_copy_time {x y : Tick} (same : sameCopy x y)
    (eq : time x = time y) : x = y :=
  Prod.ext (Prod.ext same.1 eq) same.2

theorem time_band (b : Band I) : (time '' I).OrdConnected := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht
  have inside : atTime x t ∈ I :=
    b.between x hx y hy (atTime x t) ⟨rfl, rfl⟩ ht.1 ht.2
  exact ⟨atTime x t, inside, rfl⟩

theorem from_time (b : Band I) {x y : Tick} (hx : x ∈ I) (hy : sameCopy x y)
    (yt : time y ∈ time '' I) : y ∈ I := by
  obtain ⟨z, hz, eq⟩ := yt
  have zx := b.fixed z hz x hx
  have same : z = y := tick_eq_of_copy_time ⟨zx.1.trans hy.1, zx.2.trans hy.2⟩ eq
  exact same ▸ hz

theorem band_image (b : Band I) (fixed : ∀ x ∈ I, ∀ y ∈ I, sameCopy (f x) (f y))
    (clock : Clock c) (read : ∀ x ∈ I, time (f x) = c (time x)) : Band (f '' I) := by
  have timeImage : time '' (f '' I) = c '' (time '' I) := by
    ext t
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨time x, ⟨x, hx, rfl⟩, (read x hx).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, read x hx⟩
  have connected : (time '' (f '' I)).OrdConnected := by
    rw [timeImage]
    exact ((time_band b).isPreconnected.image c clock.cont.continuousOn).ordConnected
  have imageFixed : ∀ x ∈ f '' I, ∀ y ∈ f '' I, sameCopy x y := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact fixed x hx y hy
  refine ⟨b.nonempty.image f, imageFixed, ?_⟩
  intro x hx y hy z same xz zy
  have member := connected.out (Set.mem_image_of_mem time hx) (Set.mem_image_of_mem time hy)
    (show time z ∈ Set.Icc (time x) (time y) from ⟨xz, zy⟩)
  obtain ⟨w, hw, eq⟩ := member
  have wx := imageFixed w hw x hx
  exact (tick_eq_of_copy_time ⟨wx.1.trans same.1, wx.2.trans same.2⟩ eq) ▸ hw

theorem band_preimage {J : Set Tick} (b : Band I) (j : Band J)
    (fixed : ∀ x ∈ I, ∀ y ∈ I, sameCopy (f x) (f y)) (clock : Clock c)
    (read : ∀ x ∈ I, time (f x) = c (time x)) (ne : (I ∩ f ⁻¹' J).Nonempty) :
    Band (I ∩ f ⁻¹' J) := by
  have connected : (c ⁻¹' (time '' J)).OrdConnected := by
    rcases clock.mono with inc | dec
    · exact (time_band j).preimage_mono inc.monotone
    · exact (time_band j).preimage_anti dec.antitone
  have enters {x : Tick} (hx : x ∈ I ∩ f ⁻¹' J) : time x ∈ c ⁻¹' (time '' J) := by
    change c (time x) ∈ time '' J
    rw [← read x hx.1]
    exact Set.mem_image_of_mem time hx.2
  refine ⟨ne, fun x hx y hy => b.fixed x hx.1 y hy.1, ?_⟩
  intro x hx y hy z same xz zy
  have hz := b.between x hx.1 y hy.1 z same xz zy
  have member := connected.out (enters hx) (enters hy)
    (show time z ∈ Set.Icc (time x) (time y) from ⟨xz, zy⟩)
  change c (time z) ∈ time '' J at member
  rw [← read z hz] at member
  exact ⟨hz, from_time j hx.2 (fixed x hx.1 z hz) member⟩

end Lax610153Proofs
