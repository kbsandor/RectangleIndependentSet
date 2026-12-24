import Lax610153.Corridors

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.LinkChains Lax610153.Corridors

private theorem room_bounds (e : Corridor) :
    room e ⊆ Set.Icc e.a e.d ×ˢ Set.Icc e.u e.w := by
  intro z hz
  rcases hz with hb | hn
  · exact ⟨hb.1, hb.2.1, hb.2.2.trans e.vw.le⟩
  · exact ⟨⟨e.ab.le.trans hn.1.1, hn.1.2.trans e.cd.le⟩,
      e.uv.le.trans hn.2.1, hn.2.2⟩

private theorem interior_room (e : Corridor) (z : Point) :
    z ∈ interior (room e) ↔
      (e.a < z.1 ∧ z.1 < e.d) ∧ (e.u < z.2 ∧ z.2 < e.w) ∧
        (z.2 < e.v ∨ e.b < z.1 ∧ z.1 < e.c) := by
  constructor
  · intro inside
    have bound := interior_mono (room_bounds e) inside
    rw [interior_prod_eq, interior_Icc, interior_Icc] at bound
    refine ⟨bound.1, bound.2, ?_⟩
    by_cases low : z.2 < e.v
    · exact Or.inl low
    have leftOut : (Set.Iio e.b ×ˢ Set.Ioi e.v : Region) ⊆ (room e)ᶜ := by
      intro p hp atRoom
      rcases atRoom with hb | hn
      · exact (not_lt_of_ge hb.2.2) hp.2
      · exact (not_lt_of_ge hn.1.1) hp.1
    have rightOut : (Set.Ioi e.c ×ˢ Set.Ioi e.v : Region) ⊆ (room e)ᶜ := by
      intro p hp atRoom
      rcases atRoom with hb | hn
      · exact (not_lt_of_ge hb.2.2) hp.2
      · exact (not_lt_of_ge hn.1.2) hp.1
    have leftIn : room e ⊆ (Set.Iio e.b ×ˢ Set.Ioi e.v)ᶜ := by
      simpa using Set.compl_subset_compl.mpr leftOut
    have rightIn : room e ⊆ (Set.Ioi e.c ×ˢ Set.Ioi e.v)ᶜ := by
      simpa using Set.compl_subset_compl.mpr rightOut
    have avoidsLeft := interior_mono leftIn inside
    have avoidsRight := interior_mono rightIn inside
    rw [interior_compl, closure_prod_eq, closure_Iio, closure_Ioi] at avoidsLeft
    rw [interior_compl, closure_prod_eq, closure_Ioi, closure_Ioi] at avoidsRight
    exact Or.inr ⟨lt_of_not_ge fun le => avoidsLeft ⟨le, le_of_not_gt low⟩,
      lt_of_not_ge fun le => avoidsRight ⟨le, le_of_not_gt low⟩⟩
  · rintro ⟨hx, hy, low | narrow⟩
    · have contained : (Set.Ioo e.a e.d ×ˢ Set.Ioo e.u e.v : Region) ⊆ room e :=
        fun p hp => Or.inl ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.1.le, hp.2.2.le⟩
      exact mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, hy.1, low⟩) contained)
    · have contained : (Set.Ioo e.b e.c ×ˢ Set.Ioo e.u e.w : Region) ⊆ room e := by
        intro p hp
        rcases le_total p.2 e.v with low | high
        · exact Or.inl ⟨⟨e.ab.le.trans hp.1.1.le, hp.1.2.le.trans e.cd.le⟩, hp.2.1.le, low⟩
        · exact Or.inr ⟨⟨hp.1.1.le, hp.1.2.le⟩, high, hp.2.2.le⟩
      exact mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨narrow, hy⟩) contained)

private theorem seven_links (T : ℕ → Prop) :
    (∃ i < 7, T i) ↔ T 0 ∨ T 1 ∨ T 2 ∨ T 3 ∨ T 4 ∨ T 5 ∨ T 6 := by
  constructor
  · rintro ⟨i, hi, h⟩
    have digit : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases digit with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  · rintro (h | h | h | h | h | h | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩
    · exact ⟨6, by decide, h⟩

private theorem wall_sides (e : Corridor) (z : Point) :
    z ∈ wall e ↔
      (z.1 = e.b ∧ e.v ≤ z.2 ∧ z.2 ≤ e.w) ∨
      (z.2 = e.v ∧ e.a ≤ z.1 ∧ z.1 ≤ e.b) ∨
      (z.1 = e.a ∧ e.u ≤ z.2 ∧ z.2 ≤ e.v) ∨
      (z.2 = e.u ∧ e.a ≤ z.1 ∧ z.1 ≤ e.d) ∨
      (z.1 = e.d ∧ e.u ≤ z.2 ∧ z.2 ≤ e.v) ∨
      (z.2 = e.v ∧ e.c ≤ z.1 ∧ z.1 ≤ e.d) ∨
      (z.1 = e.c ∧ e.v ≤ z.2 ∧ z.2 ≤ e.w) := by
  change (∃ i < 7, z ∈ Set.uIcc (bend e i) (bend e (i+1))) ↔ _
  rw [seven_links]
  have ad : e.a ≤ e.d := (e.ab.trans (e.bc.trans e.cd)).le
  norm_num [bend, Set.uIcc_prod_eq, Set.uIcc_self, Set.uIcc_of_le e.vw.le,
    Set.uIcc_of_ge e.vw.le, Set.uIcc_of_le e.uv.le, Set.uIcc_of_ge e.uv.le,
    Set.uIcc_of_ge e.ab.le, Set.uIcc_of_ge e.cd.le, Set.uIcc_of_le ad,
    Set.mem_prod, Set.mem_Icc, and_comm]

/-- The seam inside the neck is interior. The other seven sides and
the roof give the entire boundary. -/
theorem corridor_front (e : Corridor) : frontier (room e) = wall e ∪ roof e := by
  have closed : IsClosed (room e) :=
    (isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc)
  ext z
  rw [frontier, closed.closure_eq, Set.mem_sdiff, Set.mem_union, wall_sides, interior_room]
  change (_ ∧ _) ↔ _ ∨ ((e.b ≤ z.1 ∧ z.1 ≤ e.c) ∧ z.2 = e.w)
  constructor
  · rintro ⟨inRoom, boundary⟩
    have ⟨⟨ax, xd⟩, uy, yw⟩ := room_bounds e inRoom
    have ab := e.ab
    have cd := e.cd
    have vw := e.vw
    by_cases atA : z.1 = e.a
    · have high : z.2 ≤ e.v := by
        rcases inRoom with base | neck
        · exact base.2.2
        · have bx := neck.1.1
          linarith
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨atA, uy, high⟩)))
    by_cases atD : z.1 = e.d
    · have high : z.2 ≤ e.v := by
        rcases inRoom with base | neck
        · exact base.2.2
        · have xc := neck.1.2
          linarith
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨atD, uy, high⟩)))))
    by_cases atU : z.2 = e.u
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨atU, ax, xd⟩))))
    by_cases atW : z.2 = e.w
    · rcases inRoom with base | neck
      · have high := base.2.2
        linarith
      · exact Or.inr ⟨neck.1, atW⟩
    have strictX := And.intro (lt_of_le_of_ne ax (Ne.symm atA)) (lt_of_le_of_ne xd atD)
    have strictY := And.intro (lt_of_le_of_ne uy (Ne.symm atU)) (lt_of_le_of_ne yw atW)
    have vy : e.v ≤ z.2 := le_of_not_gt fun low =>
      boundary ⟨strictX, strictY, Or.inl low⟩
    have outer : z.1 ≤ e.b ∨ e.c ≤ z.1 := by
      by_contra! none
      exact boundary ⟨strictX, strictY, Or.inr none⟩
    rcases outer with bx | xc
    · by_cases atB : z.1 = e.b
      · exact Or.inl (Or.inl ⟨atB, vy, yw⟩)
      · have high : z.2 ≤ e.v := by
          rcases inRoom with base | neck
          · exact base.2.2
          · exact (atB (le_antisymm bx neck.1.1)).elim
        exact Or.inl (Or.inr (Or.inl ⟨le_antisymm high vy, ax, bx⟩))
    · left
      right; right; right; right; right
      by_cases atC : z.1 = e.c
      · exact Or.inr ⟨atC, vy, yw⟩
      · have high : z.2 ≤ e.v := by
          rcases inRoom with base | neck
          · exact base.2.2
          · exact (atC (le_antisymm neck.1.2 xc)).elim
        exact Or.inl ⟨le_antisymm high vy, xc, xd⟩
  · rintro (wall | ⟨hx, hy⟩)
    · rcases wall with ⟨hx, vy, yw⟩ | ⟨hy, ax, xb⟩ | ⟨hx, uy, yv⟩ | ⟨hy, ax, xd⟩ |
        ⟨hx, uy, yv⟩ | ⟨hy, cx, xd⟩ | ⟨hx, vy, yw⟩
      · refine ⟨Or.inr ⟨⟨hx.ge, hx.le.trans e.bc.le⟩, vy, yw⟩, ?_⟩
        rintro ⟨_, _, low | ⟨bx, _⟩⟩
        · exact (not_lt_of_ge vy) low
        · exact (not_lt_of_ge hx.le) bx
      · refine ⟨Or.inl ⟨⟨ax, xb.trans (e.bc.trans e.cd).le⟩,
          e.uv.le.trans hy.ge, hy.le⟩, ?_⟩
        rintro ⟨_, _, low | ⟨bx, _⟩⟩
        · exact (not_lt_of_ge hy.ge) low
        · exact (not_lt_of_ge xb) bx
      · exact ⟨Or.inl ⟨⟨hx.ge, hx.le.trans (e.ab.trans (e.bc.trans e.cd)).le⟩, uy, yv⟩,
          fun inside => (not_lt_of_ge hx.le) inside.1.1⟩
      · exact ⟨Or.inl ⟨⟨ax, xd⟩, hy.ge, hy.le.trans e.uv.le⟩,
          fun inside => (not_lt_of_ge hy.le) inside.2.1.1⟩
      · exact ⟨Or.inl ⟨⟨(e.ab.trans (e.bc.trans e.cd)).le.trans hx.ge, hx.le⟩, uy, yv⟩,
          fun inside => (not_lt_of_ge hx.ge) inside.1.2⟩
      · refine ⟨Or.inl ⟨⟨(e.ab.trans e.bc).le.trans cx, xd⟩,
          e.uv.le.trans hy.ge, hy.le⟩, ?_⟩
        rintro ⟨_, _, low | ⟨_, xc⟩⟩
        · exact (not_lt_of_ge hy.ge) low
        · exact (not_lt_of_ge cx) xc
      · refine ⟨Or.inr ⟨⟨e.bc.le.trans hx.ge, hx.le⟩, vy, yw⟩, ?_⟩
        rintro ⟨_, _, low | ⟨_, xc⟩⟩
        · exact (not_lt_of_ge vy) low
        · exact (not_lt_of_ge hx.ge) xc
    · exact ⟨Or.inr ⟨hx, e.vw.le.trans hy.ge, hy.le⟩,
        fun inside => (not_lt_of_ge hy.ge) inside.2.1.2⟩

end Lax610153Proofs
