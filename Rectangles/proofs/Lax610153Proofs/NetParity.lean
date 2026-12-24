import Lax610153Proofs.NetCells

namespace Lax610153Proofs

open Lax610153.CellGrid Lax610153.PlaneNet

/-- Keep exactly the edges belonging to one of the two drawings. -/
def toggleNet (A B : Net) : Net := fun x y => ¬ (A x y ↔ B x y)

private theorem toggle_cases {H G : Net} {p q : Site}
    (hit : toggleNet H G p q) : H p q ∨ G p q := by
  change ¬ (H p q ↔ G p q) at hit
  tauto

private theorem toggle_sub {H G K : Net}
    (left : ∀ x y, H x y → K x y) (right : ∀ x y, G x y → K x y) :
    ∀ x y, toggleNet H G x y → K x y :=
  fun x y hit => (toggle_cases hit).elim (left x y) (right x y)

theorem toggle_draw {H G : Net} (a : Drawing H) (b : Drawing G) :
    Drawing (toggleNet H G) := by
  constructor
  · intro p q hit reverse
    have ah : H p q ↔ H q p := ⟨a.sym, a.sym⟩
    have bh : G p q ↔ G q p := ⟨b.sym, b.sym⟩
    exact hit (ah.trans (reverse.trans bh.symm))
  · exact fun hit => (toggle_cases hit).elim a.unit b.unit
  · apply (a.fin.union b.fin).subset
    rintro p ⟨q, hit⟩
    exact (toggle_cases hit).elim (fun hp => Or.inl ⟨q, hp⟩) (fun hp => Or.inr ⟨q, hp⟩)

private theorem shuffle_iff (a b c d : Prop) :
    ((a ↔ b) ↔ (c ↔ d)) ↔ ((a ↔ c) ↔ (b ↔ d)) := by
  tauto

/-- Evenness of the toggled drawing means the two degrees have equal parity. -/
theorem toggle_even (H G : Net) (v : Site) :
    evenAt (toggleNet H G) v ↔ (evenAt H v ↔ evenAt G v) := by
  simp only [evenAt, toggleNet, not_iff_not]
  rw [shuffle_iff (H v (east v)) (G v (east v)) (H v (west v)) (G v (west v)),
    shuffle_iff (H v (north v)) (G v (north v)) (H v (south v)) (G v (south v))]
  exact shuffle_iff _ _ _ _

private def oneEdge (p q : Site) : Net :=
  fun x y => (x = p ∧ y = q) ∨ (x = q ∧ y = p)

private theorem one_edge_sub {H : Net} (h : Drawing H) {p q : Site} (hit : H p q) :
    ∀ x y, oneEdge p q x y → H x y := by
  rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact hit
  · exact h.sym hit

private theorem one_edge_draw {H : Net} (h : Drawing H) {p q : Site} (hit : H p q) :
    Drawing (oneEdge p q) := by
  constructor
  · rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact Or.inr ⟨hy, hx⟩
    · exact Or.inl ⟨hy, hx⟩
  · exact fun e => h.unit (one_edge_sub h hit _ _ e)
  · apply h.fin.subset
    rintro x ⟨y, e⟩
    exact ⟨y, one_edge_sub h hit _ _ e⟩

private theorem one_edge_odd_start {p q : Site} (adj : neighbor p q) :
    ¬ evenAt (oneEdge p q) p := by
  have incident (x : Site) : oneEdge p q p x ↔ x = q := by
    simp [oneEdge, grid_no_self adj]
  simp only [evenAt, incident]
  rcases grid_neighbor_iff.mp adj with rfl | rfl | rfl | rfl <;>
    simp [east, west, north, south, Prod.ext_iff] <;> omega

private theorem one_edge_even {p q : Site} (adj : neighbor p q) (x : Site) :
    evenAt (oneEdge p q) x ↔ (x = p ↔ x = q) := by
  by_cases first : x = p
  · subst x
    exact iff_of_false (one_edge_odd_start adj) (by simp [grid_no_self adj])
  by_cases last : x = q
  · subst x
    have flip : oneEdge p q = oneEdge q p := by
      funext z w
      exact propext Or.comm
    have reverse : neighbor q p := by
      unfold neighbor at *
      tauto
    rw [flip]
    exact iff_of_false (one_edge_odd_start reverse) (by simp [first])
  have absent (z : Site) : ¬ oneEdge p q x z := by simp [oneEdge, first, last]
  simp [evenAt, absent, first, last]

private theorem parity_cancel (a b c : Prop) :
    ((a ↔ b) ↔ (b ↔ c)) ↔ (a ↔ c) := by tauto

private theorem parity_close (a b c : Prop) :
    ((a ↔ b) ↔ (c ↔ a)) ↔ (c ↔ b) := by tauto

private theorem walk_parity {H : Net} (net : Drawing H) {v p q : Site}
    (path : Relation.ReflTransGen (fun x y => H x y ∧ x ≠ v ∧ y ≠ v) p q) :
    ∃ G : Net, Drawing G ∧ (∀ x y, G x y → H x y) ∧ (∀ x, ¬ G v x) ∧
      (∀ x, evenAt G x ↔ (x = p ↔ x = q)) := by
  induction path with
  | refl =>
    let G : Net := fun _ _ => False
    have graph : Drawing G := by
      refine ⟨fun h => h, fun h => h.elim, ?_⟩
      simp [support, G]
    exact ⟨G, graph, fun _ _ h => h.elim, fun _ h => h, by simp [G, evenAt]⟩
  | @tail x y _ step ih =>
    obtain ⟨G, graph, sub, noV, parity⟩ := ih
    obtain ⟨hit, xAvoid, yAvoid⟩ := step
    refine ⟨toggleNet G (oneEdge x y), toggle_draw graph (one_edge_draw net hit),
      toggle_sub sub (one_edge_sub net hit), ?_, ?_⟩
    · intro w present
      exact (toggle_cases present).elim (noV w) (by simp [oneEdge, xAvoid.symm, yAvoid.symm])
    · intro w
      rw [toggle_even, parity, one_edge_even (net.unit hit)]
      exact parity_cancel _ _ _

/-- Any two distinct neighbors at a vertex of a robust drawing have
an even subdrawing with exactly those two edges at that vertex. -/
theorem through_pair {H : Net} {v p q : Site} (net : Drawing H) (openNet : robust H)
    (a : H v p) (b : H v q) (ne : p ≠ q) :
    ∃ G : Net, Drawing G ∧ (∀ x y, G x y → H x y) ∧ (∀ x, evenAt G x) ∧
      (∀ x, G v x ↔ x = p ∨ x = q) := by
  have vp := grid_no_self (net.unit a)
  have vq := grid_no_self (net.unit b)
  have path := openNet v p ⟨v, net.sym a⟩ q ⟨v, net.sym b⟩ vp.symm vq.symm
  obtain ⟨G, graph, sub, noV, parity⟩ := walk_parity net path
  refine ⟨toggleNet (toggleNet G (oneEdge v p)) (oneEdge v q),
    toggle_draw (toggle_draw graph (one_edge_draw net a)) (one_edge_draw net b),
    toggle_sub (toggle_sub sub (one_edge_sub net a)) (one_edge_sub net b), ?_, ?_⟩
  · intro x
    rw [toggle_even, toggle_even, parity, one_edge_even (net.unit a), one_edge_even (net.unit b)]
    exact parity_close _ _ _
  · intro x
    have disjoint : ¬ (x = p ∧ x = q) := fun both => ne (both.1.symm.trans both.2)
    simp only [toggleNet, oneEdge, noV, vp, vq, true_and, false_and, or_false,
      false_iff, not_not]
    tauto

end Lax610153Proofs
