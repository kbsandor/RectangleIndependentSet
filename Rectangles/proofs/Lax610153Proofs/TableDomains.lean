import Lax610153.Bands
import Lax610153Proofs.ChartTimes

namespace Lax610153Proofs
open Lax610153.Predecessor Lax610153.Groups Lax610153.Transfer Lax610153.Copies
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Intervals Lax610153.Orientation
open Lax610153.Versions Lax610153.Bands

variable {B : Cell} {A : Source B} {m s : ℕ}

private theorem arc_tick_inside (r : Record A m s) {e : Arc} (he : e ∈ r.D) {i : Entry}
    (hi : i = e.pos ∨ i = e.neg) {t : ℝ} (ht : t ∈ e.span) :
    readAt A r.R i t ∈ states r := by
  obtain ⟨panel, _, _, bounds⟩ := arc_read_range r he hi
  exact ⟨panel, bounds (Set.mem_image_of_mem _ ht)⟩

theorem pair_inside (r : Record A m s) (x y : Tick) (xy : r.P x y) : x ∈ states r := by
  rcases (r.table.graph _ _).mp xy with ⟨e, he, t, ht, hx, _⟩ | ⟨e, he, t, ht, _, hx⟩
  · exact hx ▸ arc_tick_inside r he (Or.inl rfl) ht
  · exact hx ▸ arc_tick_inside r he (Or.inr rfl) ht

private theorem arc_band (r : Record A m s) {e : Arc} (he : e ∈ r.D) {i : Entry}
    (hi : i = e.pos ∨ i = e.neg) : Band (readAt A r.R i '' e.span) := by
  obtain ⟨_, nonempty, interval, _⟩ := arc_read_range r he hi
  obtain ⟨_, t, ht, _⟩ := nonempty
  refine ⟨⟨readAt A r.R i t, Set.mem_image_of_mem _ ht⟩, ?_, ?_⟩
  · rintro _ ⟨p, _, rfl⟩ _ ⟨q, _, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ z hz low high
    have inside : time z ∈ priorReading A i '' e.span :=
      interval.out (Set.mem_image_of_mem _ hp) (Set.mem_image_of_mem _ hq)
        (show time z ∈ Set.Icc (priorReading A i p) (priorReading A i q) from ⟨low, high⟩)
    obtain ⟨u, hu, eq⟩ := inside
    exact ⟨u, hu, Prod.ext (Prod.ext hz.1 eq) hz.2⟩

private def arcPort (e : Arc) (b : Bool) : Entry := if b then e.pos else e.neg

private theorem arc_port (e : Arc) (b : Bool) : arcPort e b = e.pos ∨ arcPort e b = e.neg := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem arc_pair_at (r : Record A m s) {e : Arc} (he : e ∈ r.D) (b : Bool)
    {t : ℝ} (ht : t ∈ e.span) :
    r.P (readAt A r.R (arcPort e b) t) (readAt A r.R (arcPort e (!b)) t) := by
  apply (r.table.graph _ _).mpr
  cases b
  · exact Or.inr ⟨e, he, t, ht, rfl, rfl⟩
  · exact Or.inl ⟨e, he, t, ht, rfl, rfl⟩

/-- Each common arc contributes one directed band from either of its banks. -/
theorem table_domains (r : Record A m s) :
    ∃ F : Set (Set Tick), F.Finite ∧ F.ncard ≤ 2 * r.D.ncard ∧
      (∀ I ∈ F, Band I ∧ I ⊆ states r ∧
        ∀ x ∈ I, ∀ y ∈ I, ∀ u v, r.P x u → r.P y v → sameCopy u v) ∧
      (∀ x, x ∈ ⋃₀ F ↔ ∃ y, r.P x y) := by
  let piece (z : Arc × Bool) := readAt A r.R (arcPort z.1 z.2) '' z.1.span
  let F := piece '' (r.D ×ˢ (Set.univ : Set Bool))
  have domainFinite : (r.D ×ˢ (Set.univ : Set Bool)).Finite :=
    r.table.finite.prod Set.finite_univ
  have size : F.ncard ≤ 2 * r.D.ncard := by
    calc
      F.ncard ≤ (r.D ×ˢ (Set.univ : Set Bool)).ncard := Set.ncard_image_le domainFinite
      _ = 2 * r.D.ncard := by
        rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.mul_comm]
  refine ⟨F, domainFinite.image _, size, ?_, ?_⟩
  · rintro I ⟨⟨e, b⟩, ⟨he, _⟩, rfl⟩
    refine ⟨arc_band r he (arc_port e b), ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact arc_tick_inside r he (arc_port e b) ht
    · rintro x ⟨t, ht, rfl⟩ y ⟨p, hp, rfl⟩ u v xu yv
      have left := r.pairs.matching.1 _ _ _ xu (arc_pair_at r he b ht)
      have right := r.pairs.matching.1 _ _ _ yv (arc_pair_at r he b hp)
      rw [left, right]
      exact ⟨rfl, rfl⟩
  · intro x
    constructor
    · rintro ⟨I, ⟨⟨e, b⟩, ⟨he, _⟩, rfl⟩, ⟨t, ht, rfl⟩⟩
      exact ⟨_, arc_pair_at r he b ht⟩
    · rintro ⟨y, xy⟩
      rcases (r.table.graph _ _).mp xy with ⟨e, he, t, ht, hx, _⟩ | ⟨e, he, t, ht, _, hx⟩
      · exact ⟨piece (e, true), ⟨(e, true), ⟨he, Set.mem_univ _⟩, rfl⟩, t, ht, hx⟩
      · exact ⟨piece (e, false), ⟨(e, false), ⟨he, Set.mem_univ _⟩, rfl⟩, t, ht, hx⟩

end Lax610153Proofs
