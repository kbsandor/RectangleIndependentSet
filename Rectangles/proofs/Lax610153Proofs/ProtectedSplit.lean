import Lax610153.Detours
import Mathlib.Order.Interval.Set.UnorderedInterval

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.LinkChains

private def linePoint (d : Bool) (k t : ℝ) : Point := if d then (k,t) else (t,k)

private def acrossAxis (B : Box ℝ) (d : Bool) := if d then B.x else B.y

private def alongAxis (B : Box ℝ) (d : Bool) := if d then B.y else B.x

private theorem line_injective (d : Bool) (k : ℝ) : Function.Injective (linePoint d k) := by
  cases d
  · exact fun _ _ h => congrArg Prod.fst h
  · exact fun _ _ h => congrArg Prod.snd h

private theorem line_membership (d : Bool) (k a b : ℝ) (z : Point) :
    z ∈ Set.uIcc (linePoint d k a) (linePoint d k b) ↔
      ∃ t ∈ Set.uIcc a b, z = linePoint d k t := by
  rw [Set.uIcc_prod_eq]
  cases d
  · change (z.1 ∈ Set.uIcc a b ∧ z.2 ∈ Set.uIcc k k) ↔ _
    simp only [Set.uIcc_self, Set.mem_singleton_iff]
    exact ⟨fun hz => ⟨z.1, hz.1, Prod.ext rfl hz.2⟩,
      fun ⟨t, ht, eq⟩ => by rw [eq]; exact ⟨ht, rfl⟩⟩
  · change (z.1 ∈ Set.uIcc k k ∧ z.2 ∈ Set.uIcc a b) ↔ _
    simp only [Set.uIcc_self, Set.mem_singleton_iff]
    exact ⟨fun hz => ⟨z.2, hz.2, Prod.ext hz.1 rfl⟩,
      fun ⟨t, ht, eq⟩ => by rw [eq]; exact ⟨rfl, ht⟩⟩

private theorem line_between {d : Bool} {k a b t : ℝ} :
    linePoint d k t ∈ Set.uIcc (linePoint d k a) (linePoint d k b) ↔ t ∈ Set.uIcc a b := by
  rw [line_membership]
  exact ⟨fun ⟨s, hs, eq⟩ => (line_injective d k eq).symm ▸ hs,
    fun ht => ⟨t, ht, rfl⟩⟩

private theorem line_on_box (B : Box ℝ) (d : Bool) (k t : ℝ) :
    linePoint d k t ∈ boxSet B ↔
      k ∈ Set.Icc (acrossAxis B d).lo (acrossAxis B d).hi ∧
      t ∈ Set.Icc (alongAxis B d).lo (alongAxis B d).hi := by
  cases d
  · exact and_comm
  · rfl

private theorem line_in_open_box (B : Box ℝ) (d : Bool) (k t : ℝ) :
    linePoint d k t ∈ interior (boxSet B) ↔
      k ∈ Set.Ioo (acrossAxis B d).lo (acrossAxis B d).hi ∧
      t ∈ Set.Ioo (alongAxis B d).lo (alongAxis B d).hi := by
  rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
  cases d
  · exact and_comm
  · rfl

private def interval_split_data (l r p q u v : ℝ) : Prop :=
  u ∈ Set.Icc l r ∧ v ∈ Set.Icc l r ∧ (u = l ∨ u = r) ∧ (v = l ∨ v = r) ∧
  Set.uIcc p u ⊆ Set.uIcc p q ∧ Set.uIcc v q ⊆ Set.uIcc p q ∧
  (∀ z ∈ Set.uIcc p u, z ∈ Set.Icc l r → z = u) ∧
  (∀ z ∈ Set.uIcc v q, z ∈ Set.Icc l r → z = v) ∧
  (∀ z ∈ Set.uIcc p u, ∀ w ∈ Set.uIcc v q, Set.uIcc u v ⊆ Set.uIcc z w) ∧
  ∀ z ∈ Set.uIcc p q, z ∈ Set.uIcc p u ∨ z ∈ Set.uIcc v q ∨
    (z ∈ Set.uIcc u v ∧ z ∈ Set.Icc l r)

private theorem ordered_interval_split {l r p q : ℝ} (pq : p ≤ q)
    (meet : (Set.uIcc p q ∩ Set.Icc l r).Nonempty)
    (pOut : p ∉ Set.Icc l r) (qOut : q ∉ Set.Icc l r) :
    interval_split_data l r p q l r := by
  obtain ⟨t, onLink, inBox⟩ := meet
  rw [Set.uIcc_of_le pq] at onLink
  have lr : l ≤ r := inBox.1.trans inBox.2
  have pl : p < l := lt_of_not_ge fun le => pOut ⟨le, onLink.1.trans inBox.2⟩
  have rq : r < q := lt_of_not_ge fun le => qOut ⟨inBox.1.trans onLink.2, le⟩
  unfold interval_split_data
  simp only [Set.uIcc_of_le pq, Set.uIcc_of_le pl.le, Set.uIcc_of_le rq.le, Set.uIcc_of_le lr,
    true_or, or_true, true_and]
  refine ⟨⟨le_rfl, lr⟩, ⟨lr, le_rfl⟩,
    Set.Icc_subset_Icc le_rfl (lr.trans rq.le), Set.Icc_subset_Icc (pl.le.trans lr) le_rfl,
    ?_, ?_, ?_, ?_⟩
  · exact fun z hz hzBox => le_antisymm hz.2 hzBox.1
  · exact fun z hz hzBox => le_antisymm hzBox.2 hz.1
  · intro z hz w hw
    rw [Set.uIcc_of_le (hz.2.trans (lr.trans hw.1))]
    exact Set.Icc_subset_Icc hz.2 hw.1
  · intro z hz
    by_cases left : z ≤ l
    · exact Or.inl ⟨hz.1, left⟩
    · by_cases right : r ≤ z
      · exact Or.inr (Or.inl ⟨right, hz.2⟩)
      · exact Or.inr (Or.inr ⟨⟨le_of_not_ge left, le_of_not_ge right⟩,
          ⟨le_of_not_ge left, le_of_not_ge right⟩⟩)

private theorem scalar_interval_split {l r p q : ℝ} (meet : (Set.uIcc p q ∩ Set.Icc l r).Nonempty)
    (pOut : p ∉ Set.Icc l r) (qOut : q ∉ Set.Icc l r) :
    ∃ u v, interval_split_data l r p q u v := by
  rcases le_total p q with fwd | rev
  · exact ⟨l, r, ordered_interval_split fwd meet pOut qOut⟩
  · have meet' : (Set.uIcc q p ∩ Set.Icc l r).Nonempty := by rwa [Set.uIcc_comm]
    obtain ⟨lBox, rBox, lSide, rSide, first, second, firstHit, secondHit, middle, covers⟩ :=
      ordered_interval_split rev meet' qOut pOut
    refine ⟨r, l, rBox, lBox, rSide, lSide, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Set.uIcc_comm p r, Set.uIcc_comm p q] using second
    · simpa only [Set.uIcc_comm l q, Set.uIcc_comm p q] using first
    · intro z hz
      exact secondHit z (Set.uIcc_comm p r ▸ hz)
    · intro z hz
      exact firstHit z (Set.uIcc_comm l q ▸ hz)
    · intro z hz w hw
      rw [Set.uIcc_comm r l, Set.uIcc_comm z w]
      exact middle w (Set.uIcc_comm l q ▸ hw) z (Set.uIcc_comm p r ▸ hz)
    · intro z hz
      rcases covers z (Set.uIcc_comm p q ▸ hz) with before | after | ⟨within, contained⟩
      · exact Or.inr (Or.inl (Set.uIcc_comm q l ▸ before))
      · exact Or.inl (Set.uIcc_comm r p ▸ after)
      · exact Or.inr (Or.inr ⟨Set.uIcc_comm l r ▸ within, contained⟩)

private theorem line_boundary {B : Box ℝ} {d : Bool} {k t : ℝ}
    (fixed : k ∈ Set.Icc (acrossAxis B d).lo (acrossAxis B d).hi)
    (vary : t ∈ Set.Icc (alongAxis B d).lo (alongAxis B d).hi)
    (side : t = (alongAxis B d).lo ∨ t = (alongAxis B d).hi) :
    linePoint d k t ∈ frontier (boxSet B) := by
  refine ⟨subset_closure ((line_on_box B d k t).mpr ⟨fixed, vary⟩), ?_⟩
  intro inside
  have openAlong := ((line_in_open_box B d k t).mp inside).2
  rcases side with low | high
  · exact openAlong.1.ne low.symm
  · exact openAlong.2.ne high

private theorem protected_split_line {B : Box ℝ} (d : Bool) (k p q : ℝ)
    (meet : (Set.uIcc (linePoint d k p) (linePoint d k q) ∩ boxSet B).Nonempty)
    (a : linePoint d k p ∉ boxSet B) (b : linePoint d k q ∉ boxSet B) :
    ∃ u ∈ frontier (boxSet B), ∃ v ∈ frontier (boxSet B),
      aligned (linePoint d k p) u ∧ aligned v (linePoint d k q) ∧
      Set.uIcc (linePoint d k p) u ⊆ Set.uIcc (linePoint d k p) (linePoint d k q) ∧
      Set.uIcc v (linePoint d k q) ⊆ Set.uIcc (linePoint d k p) (linePoint d k q) ∧
      (∀ z ∈ Set.uIcc (linePoint d k p) u, z ∈ boxSet B → z = u) ∧
      (∀ z ∈ Set.uIcc v (linePoint d k q), z ∈ boxSet B → z = v) ∧
      (∀ z ∈ Set.uIcc (linePoint d k p) u, ∀ w ∈ Set.uIcc v (linePoint d k q),
        Set.uIcc u v ⊆ Set.uIcc z w) ∧
      ∀ z ∈ Set.uIcc (linePoint d k p) (linePoint d k q),
        z ∈ Set.uIcc (linePoint d k p) u ∨ z ∈ Set.uIcc v (linePoint d k q) ∨
          (z ∈ Set.uIcc u v ∧ z ∈ boxSet B) := by
  obtain ⟨z, hz, shell⟩ := meet
  obtain ⟨t, onLine, rfl⟩ := (line_membership d k p q z).mp hz
  obtain ⟨fixed, along⟩ := (line_on_box B d k t).mp shell
  have outsideP : p ∉ Set.Icc (alongAxis B d).lo (alongAxis B d).hi :=
    fun hp => a ((line_on_box B d k p).mpr ⟨fixed, hp⟩)
  have outsideQ : q ∉ Set.Icc (alongAxis B d).lo (alongAxis B d).hi :=
    fun hq => b ((line_on_box B d k q).mpr ⟨fixed, hq⟩)
  obtain ⟨u, v, uBox, vBox, uSide, vSide, pre, post, first, last, span, parts⟩ :=
    scalar_interval_split ⟨t, onLine, along⟩ outsideP outsideQ
  have lined (x y : ℝ) : aligned (linePoint d k x) (linePoint d k y) := by
    cases d
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨linePoint d k u, line_boundary fixed uBox uSide, linePoint d k v,
    line_boundary fixed vBox vSide, lined p u, lined v q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := (line_membership d k p u z).mp hz
    exact line_between.mpr (pre hx)
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := (line_membership d k v q z).mp hz
    exact line_between.mpr (post hx)
  · intro z hz inside
    obtain ⟨x, hx, rfl⟩ := (line_membership d k p u z).mp hz
    exact congrArg (linePoint d k) (first x hx ((line_on_box B d k x).mp inside).2)
  · intro z hz inside
    obtain ⟨x, hx, rfl⟩ := (line_membership d k v q z).mp hz
    exact congrArg (linePoint d k) (last x hx ((line_on_box B d k x).mp inside).2)
  · intro z hz w hw s hs
    obtain ⟨x, hx, rfl⟩ := (line_membership d k p u z).mp hz
    obtain ⟨y, hy, rfl⟩ := (line_membership d k v q w).mp hw
    obtain ⟨s', hs', rfl⟩ := (line_membership d k u v s).mp hs
    exact line_between.mpr (span x hx y hy hs')
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := (line_membership d k p q z).mp hz
    rcases parts x hx with before | after | ⟨between, inside⟩
    · exact Or.inl (line_between.mpr before)
    · exact Or.inr (Or.inl (line_between.mpr after))
    · exact Or.inr (Or.inr ⟨line_between.mpr between, (line_on_box B d k x).mpr ⟨fixed, inside⟩⟩)

/-- An aligned crossing of a closed box has two ordered contacts. The
middle interval is retained in the accounting even on a boundary side. -/
theorem protected_split {B : Box ℝ} {p q : Point} (axis : aligned p q)
    (meet : (Set.uIcc p q ∩ boxSet B).Nonempty) (a : p ∉ boxSet B) (b : q ∉ boxSet B) :
    ∃ u ∈ frontier (boxSet B), ∃ v ∈ frontier (boxSet B), aligned p u ∧ aligned v q ∧
      Set.uIcc p u ⊆ Set.uIcc p q ∧ Set.uIcc v q ⊆ Set.uIcc p q ∧
      (∀ z ∈ Set.uIcc p u, z ∈ boxSet B → z = u) ∧
      (∀ z ∈ Set.uIcc v q, z ∈ boxSet B → z = v) ∧
      (∀ z ∈ Set.uIcc p u, ∀ w ∈ Set.uIcc v q, Set.uIcc u v ⊆ Set.uIcc z w) ∧
      (∀ z ∈ Set.uIcc p q, z ∈ Set.uIcc p u ∨ z ∈ Set.uIcc v q ∨
        (z ∈ Set.uIcc u v ∧ z ∈ boxSet B)) := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  rcases axis with same | same
  · change p₁ = q₁ at same
    subst q₁
    exact protected_split_line true p₁ p₂ q₂ meet a b
  · change p₂ = q₂ at same
    subst q₂
    exact protected_split_line false p₂ p₁ q₁ meet a b

private theorem interval_extreme {l r x u v : ℝ} (xEnd : x = l ∨ x = r)
    (hu : u ∈ Set.Icc l r) (hv : v ∈ Set.Icc l r) (hx : x ∈ Set.uIcc u v) :
    x = u ∨ x = v := by
  rcases le_total u v with le | le
  · rw [Set.uIcc_of_le le] at hx
    rcases xEnd with rfl | rfl
    · exact Or.inl (le_antisymm hu.1 hx.1)
    · exact Or.inr (le_antisymm hx.2 hv.2)
  · rw [Set.uIcc_comm, Set.uIcc_of_le le] at hx
    rcases xEnd with rfl | rfl
    · exact Or.inr (le_antisymm hv.1 hx.1)
    · exact Or.inl (le_antisymm hx.2 hu.2)

private theorem protected_open_line {B : Box ℝ} (d : Bool) (k p q : ℝ)
    (meet : (Set.uIcc (linePoint d k p) (linePoint d k q) ∩ interior (boxSet B)).Nonempty)
    {z : Point} (onLine : z ∈ Set.uIcc (linePoint d k p) (linePoint d k q))
    (shell : z ∈ boxSet B) (outside : z ∉ interior (boxSet B)) :
    ∀ u ∈ Set.uIcc (linePoint d k p) (linePoint d k q) ∩ boxSet B,
      ∀ v ∈ Set.uIcc (linePoint d k p) (linePoint d k q) ∩ boxSet B,
        z ∈ Set.uIcc u v → z = u ∨ z = v := by
  obtain ⟨t, tLink, tInside⟩ := meet
  obtain ⟨s, _, rfl⟩ := (line_membership d k p q t).mp tLink
  have fixed := ((line_in_open_box B d k s).mp tInside).1
  obtain ⟨x, _, rfl⟩ := (line_membership d k p q z).mp onLine
  have inBox := ((line_on_box B d k x).mp shell).2
  have extreme : x = (alongAxis B d).lo ∨ x = (alongAxis B d).hi := by
    by_contra! strict
    exact outside ((line_in_open_box B d k x).mpr ⟨fixed,
      lt_of_le_of_ne inBox.1 strict.1.symm, lt_of_le_of_ne inBox.2 strict.2⟩)
  intro u hu v hv between
  obtain ⟨a, _, rfl⟩ := (line_membership d k p q u).mp hu.1
  obtain ⟨b, _, rfl⟩ := (line_membership d k p q v).mp hv.1
  exact (interval_extreme extreme ((line_on_box B d k a).mp hu.2).2
    ((line_on_box B d k b).mp hv.2).2 (line_between.mp between)).imp
    (congrArg (linePoint d k)) (congrArg (linePoint d k))

/-- When the original link crosses the open box, a perimeter point
cannot lie strictly between two shell points on that same link. -/
theorem protected_open {B : Box ℝ} {p q : Point} (axis : aligned p q)
    (meet : (Set.uIcc p q ∩ interior (boxSet B)).Nonempty) {z : Point}
    (onLine : z ∈ Set.uIcc p q) (shell : z ∈ boxSet B) (outside : z ∉ interior (boxSet B)) :
    ∀ u ∈ Set.uIcc p q ∩ boxSet B, ∀ v ∈ Set.uIcc p q ∩ boxSet B,
      z ∈ Set.uIcc u v → z = u ∨ z = v := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  rcases axis with same | same
  · change p₁ = q₁ at same
    subst q₁
    exact protected_open_line true p₁ p₂ q₂ meet onLine shell outside
  · change p₂ = q₂ at same
    subst q₂
    exact protected_open_line false p₂ p₁ q₁ meet onLine shell outside

end Lax610153Proofs
