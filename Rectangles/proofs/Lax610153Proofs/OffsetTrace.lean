import Lax610153.Readings

namespace Lax610153Proofs
open Lax610153.Readings Lax610153.Traversals Lax610153.Copies

variable {R : Edge → Edge → Prop}

private theorem offset_hop_edge
    (unique : ∀ x y z, R x y → R x z → y = z) {x y : Edge} (h : R x y) :
    hop R (some x) = some y := by
  classical
  have existsEdge : ∃ z, R x z := ⟨y, h⟩
  change (if e : ∃ z, R x z then some e.choose else none) = some y
  rw [dif_pos existsEdge]
  exact congrArg some (unique _ _ _ existsEdge.choose_spec h)

private theorem offset_forward {a : ℤ → Edge} {l u i : ℤ}
    (p : PartialMatching R) (c : chain R a l u) (n : ℕ) (lo : l ≤ i)
    (hi : i + (n : ℤ) ≤ u) :
    (hop R)^[n] (some (a i)) = some (a (i + (n : ℤ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have eq : i + (n.succ : ℤ) = i + (n : ℤ) + 1 := by omega
    rw [eq]
    exact offset_hop_edge p.1 (c (i + (n : ℤ)) (by omega) (by omega))

private theorem offset_backward {a : ℤ → Edge} {l u i : ℤ}
    (p : PartialMatching R) (c : chain R a l u) (n : ℕ) (lo : l ≤ i - (n : ℤ))
    (hi : i ≤ u) :
    (hop (Function.swap R))^[n] (some (a i)) = some (a (i - (n : ℤ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have step := c (i - (n.succ : ℤ)) lo (by omega)
    have eq : i - (n.succ : ℤ) + 1 = i - (n : ℤ) := by omega
    rw [eq] at step
    exact offset_hop_edge (R := Function.swap R) p.2 step

/-- Signed offsets recover the corresponding indexed traversal on a matched chain. -/
theorem offset_chain {a : ℤ → Edge} {l u i j : ℤ} (p : PartialMatching R)
    (c : chain R a l u) (hi : i ∈ Set.Icc l u) (hj : i+j ∈ Set.Icc l u) :
    offset R (a i) j = some (a (i+j)) := by
  by_cases nonneg : 0 ≤ j
  · rw [offset, if_pos nonneg]
    have idx : (j.toNat : ℤ) = j := Int.toNat_of_nonneg nonneg
    simpa only [idx] using offset_forward p c j.toNat hi.1 (by simpa only [idx] using hj.2)
  · rw [offset, if_neg nonneg]
    have cast : ((-j).toNat : ℤ) = -j := Int.toNat_of_nonneg (by omega)
    have idx : i - ((-j).toNat : ℤ) = i+j := by omega
    simpa only [idx] using offset_backward p c (-j).toNat (by simpa only [idx] using hj.1) hi.2

private theorem offset_rev_rev (x : Edge) : rev (rev x) = x := by
  cases x
  rfl

private theorem hop_through_rev (p : PartialMatching R) (flip : ∀ x y, R x y → R (rev y) (rev x))
    (z : Option Edge) : hop R (z.map rev) = (hop (Function.swap R) z).map rev := by
  classical
  cases z with
  | none => rfl
  | some x =>
    by_cases hit : ∃ y, Function.swap R x y
    · obtain ⟨y, hy⟩ := hit
      have forw := offset_hop_edge p.1 (flip _ _ hy)
      have back := offset_hop_edge (R := Function.swap R) p.2 hy
      simpa only [Option.map_some, back] using forw
    · have miss : ¬ ∃ y, R (rev x) y := by
        rintro ⟨y, h⟩
        have back := flip _ _ h
        rw [offset_rev_rev] at back
        exact hit ⟨rev y, back⟩
      simp only [hop, Option.map_some, Option.bind_some, dif_neg miss, dif_neg hit, Option.map_none]

private theorem iterated_hop_through_rev (p : PartialMatching R)
    (flip : ∀ x y, R x y → R (rev y) (rev x)) (n : ℕ) (z : Option Edge) :
    (hop R)^[n] (z.map rev) = ((hop (Function.swap R))^[n] z).map rev := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact hop_through_rev p flip _

/-- Reversing a traversal reverses the direction of every signed offset,
including an offset at which the chain has already stopped. -/
theorem offset_reverse (p : PartialMatching R)
    (flip : ∀ x y, R x y → R (rev y) (rev x)) (x : Edge) (i : ℤ) :
    offset R (rev x) i = (offset R x (-i)).map rev := by
  by_cases zero : i = 0
  · subst i
    simp [offset]
  by_cases pos : 0 < i
  · have neg : ¬ 0 ≤ -i := by omega
    rw [offset, offset, if_pos pos.le, if_neg neg, neg_neg]
    exact iterated_hop_through_rev p flip i.toNat (some x)
  · have neg : ¬ 0 ≤ i := by omega
    have nonneg : 0 ≤ -i := by omega
    rw [offset, offset, if_neg neg, if_pos nonneg]
    exact iterated_hop_through_rev (R := Function.swap R)
      ⟨p.2, p.1⟩ (fun y z h => flip z y h) (-i).toNat (some x)

end Lax610153Proofs
