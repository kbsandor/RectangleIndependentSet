import Lax610153.BoundaryTime
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Four gates in the boundary order
-/

namespace Lax610153Proofs

open Lax610153.GridIndex Lax610153.BoundaryTime

private noncomputable def rankValue (D : Finset ℝ) : Fin D.card ↪o ℝ :=
  D.orderEmbOfFin rfl

private theorem rank_block_count (D : Finset ℝ) (P : ℝ → Prop) [DecidablePred P]
    (j m : ℕ) (room : j + m ≤ D.card)
    (all : ∀ i : Fin m, P (rankValue D ⟨j + i.val, by omega⟩)) : m ≤ (D.filter P).card := by
  let atRank (i : Fin m) : Fin D.card := ⟨j + i.val, by omega⟩
  have injective : Function.Injective atRank := by
    intro i i' same
    have val := congrArg Fin.val same
    apply Fin.ext
    dsimp only [atRank] at val
    omega
  have maps : Set.MapsTo (fun i => rankValue D (atRank i)) (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
      (D.filter P : Set ℝ) := fun i _ =>
    Finset.mem_filter.mpr ⟨D.orderEmbOfFin_mem rfl (atRank i), all i⟩
  have count := Finset.card_le_card_of_injOn (fun i => rankValue D (atRank i)) maps
    ((rankValue D).injective.comp injective).injOn
  simpa using count

private theorem rank_interval_count (D : Finset ℝ) (j m : ℕ) (right : j + m < D.card) :
    m ≤ (D.filter (fun x => rankValue D ⟨j, by omega⟩ ≤ x ∧
      x < rankValue D ⟨j + m, right⟩)).card := by
  apply rank_block_count D _ j m right.le
  intro i
  exact ⟨(rankValue D).monotone (by change j ≤ j + i.val; omega),
    (rankValue D).strictMono (by change j + i.val < j + m; omega)⟩

private theorem rank_tail_count (D : Finset ℝ) (j m : ℕ)
    (left : j < D.card) (room : j + m ≤ D.card) :
    m ≤ (D.filter (fun x => rankValue D ⟨j, left⟩ ≤ x)).card := by
  apply rank_block_count D _ j m room
  intro i
  exact (rankValue D).monotone (by change j ≤ j + i.val; omega)

private theorem near_symm {x y : Color} (h : near x y) : near y x := by
  rcases h with eq | forward | backward
  · exact Or.inl eq.symm
  · exact Or.inr (Or.inr forward)
  · exact Or.inr (Or.inl backward)

private theorem ordered_opposites (g : Gates) {x y : ℝ} (order : x ≤ y)
    (opposite : ¬ near (band g x) (band g y)) :
    (x < g.a ∧ g.b ≤ y ∧ y < g.c) ∨
    (x < g.b ∧ g.c ≤ y ∧ y < g.d) ∨
    (g.b ≤ x ∧ x < g.c ∧ g.d ≤ y) := by
  unfold band at opposite
  split_ifs at opposite
  all_goals
    first
    | exact (opposite (by unfold near; decide)).elim
    | left; exact ⟨by assumption, le_of_not_gt (by assumption), by assumption⟩
    | right; left; exact ⟨by assumption, le_of_not_gt (by assumption), by assumption⟩
    | right; right; exact ⟨le_of_not_gt (by assumption), by assumption, le_of_not_gt (by assumption)⟩
    | exfalso; linarith [g.ab, g.bc, g.cd]

/-- Four rank gates ensure that each of the two arcs between opposite
bands contains at least one eighth of the marked boundary times. -/
theorem choose_gates (D : Finset ℝ) (big : 16 ≤ D.card) :
    ∃ g : Gates, g.a ∈ D ∧ g.b ∈ D ∧ g.c ∈ D ∧ g.d ∈ D ∧
      ∀ x y : ℝ, ¬ near (band g x) (band g y) →
        D.card ≤ 8 * betweenCount D x y ∧ D.card ≤ 8 * outsideCount D x y := by
  classical
  let m := D.card / 4
  have pos : 0 < m := by dsimp [m]; omega
  have room : m + m + m + m ≤ D.card := by dsimp [m]; omega
  have ample : D.card ≤ 8 * m := by dsimp [m]; omega
  let e := rankValue D
  let a : Fin D.card := ⟨0, by omega⟩
  let b : Fin D.card := ⟨m, by omega⟩
  let c : Fin D.card := ⟨m + m, by omega⟩
  let d : Fin D.card := ⟨m + m + m, by omega⟩
  let g : Gates := ⟨e a, e b, e c, e d, e.strictMono (by change 0 < m; omega),
    e.strictMono (by change m < m + m; omega),
    e.strictMono (by change m + m < m + m + m; omega)⟩
  have zeroBand : m ≤ (D.filter (fun t => g.a ≤ t ∧ t < g.b)).card := by
    simpa only [g, a, b, e, Nat.zero_add] using rank_interval_count D 0 m (by omega)
  have oneBand : m ≤ (D.filter (fun t => g.b ≤ t ∧ t < g.c)).card :=
    rank_interval_count D m m (by omega)
  have twoBand : m ≤ (D.filter (fun t => g.c ≤ t ∧ t < g.d)).card :=
    rank_interval_count D (m + m) m (by omega)
  have wrapBand : m ≤ (D.filter (fun t => g.d ≤ t)).card :=
    rank_tail_count D (m + m + m) m (by omega) room
  have ordered (x y : ℝ) (le : x ≤ y) (opposite : ¬ near (band g x) (band g y)) :
      D.card ≤ 8 * betweenCount D x y ∧ D.card ≤ 8 * outsideCount D x y := by
    have between (P : ℝ → Prop) [DecidablePred P] (count : m ≤ (D.filter P).card)
        (inside : ∀ t, P t → x < t ∧ t < y) : D.card ≤ 8 * betweenCount D x y := by
      apply ample.trans (Nat.mul_le_mul_left _ (count.trans (Finset.card_le_card ?_)))
      intro t ht
      have h := Finset.mem_filter.mp ht
      simpa only [betweenCount, Finset.mem_filter, min_eq_left le, max_eq_right le] using
        And.intro h.1 (inside t h.2)
    have outside (P : ℝ → Prop) [DecidablePred P] (count : m ≤ (D.filter P).card)
        (away : ∀ t, P t → t < x ∨ y < t) : D.card ≤ 8 * outsideCount D x y := by
      apply ample.trans (Nat.mul_le_mul_left _ (count.trans (Finset.card_le_card ?_)))
      intro t ht
      have h := Finset.mem_filter.mp ht
      simpa only [outsideCount, Finset.mem_filter, min_eq_left le, max_eq_right le] using
        And.intro h.1 (away t h.2)
    rcases ordered_opposites g le opposite with ⟨xLow, yMid, yHigh⟩ |
      ⟨xLow, yMid, yHigh⟩ | ⟨xLow, xHigh, yHigh⟩
    · exact ⟨between _ zeroBand (fun _ ht => ⟨xLow.trans_le ht.1, ht.2.trans_le yMid⟩),
        outside _ twoBand (fun _ ht => Or.inr (yHigh.trans_le ht.1))⟩
    · exact ⟨between _ oneBand (fun _ ht => ⟨xLow.trans_le ht.1, ht.2.trans_le yMid⟩),
        outside _ wrapBand (fun _ ht => Or.inr (yHigh.trans_le ht))⟩
    · exact ⟨between _ twoBand (fun _ ht => ⟨xHigh.trans_le ht.1, ht.2.trans_le yHigh⟩),
        outside _ zeroBand (fun _ ht => Or.inl (ht.2.trans_le xLow))⟩
  refine ⟨g, D.orderEmbOfFin_mem rfl a, D.orderEmbOfFin_mem rfl b,
    D.orderEmbOfFin_mem rfl c, D.orderEmbOfFin_mem rfl d, ?_⟩
  intro x y opposite
  rcases le_total x y with forward | backward
  · exact ordered x y forward opposite
  · simpa only [betweenCount, outsideCount, min_comm y x, max_comm y x] using
      ordered y x backward (fun h => opposite (near_symm h))

end Lax610153Proofs
