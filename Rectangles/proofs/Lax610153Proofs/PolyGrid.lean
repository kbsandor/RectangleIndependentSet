import Lax610153.GridDescriptions
import Lax610153Proofs.PolyIntSum
import Lax610153Proofs.TestCore
import Lax610153Proofs.SetRange
import Lax610153Proofs.SetQuery
import Lax610153Proofs.SetOps

namespace Lax610153Proofs

open Lax610153.Computing Lax610153.CellGrid Lax610153.GridDescriptions
open Lax610153.Ranking Lax610153.PlaneNet

variable {I : Type} {c : Ctx I} {n : I → ℕ}

theorem tests_int (c : Ctx I) : TestsEq c (fun _ => ℤ) :=
  fun _ => poly_int_eq

theorem tests_site (c : Ctx I) : TestsEq c (fun _ => Site) :=
  tests_pair (A := fun _ : I => ℤ) (B := fun _ : I => ℤ) (tests_int c) (tests_int c)

theorem poly_block {x y : I → ℤ} (a : Poly c x) (b : Poly c y) :
    Poly c (fun i => block (x i) (y i)) := by
  have count := poly_int_toNat (poly_int_sub (poly_int_add b (poly_int_const c 1)) a)
  refine poly_image (tests_int c) (fun i (j : ℕ) => x i+(j:ℤ)) (poly_range count) ?_
  intro J d r j ext _ curr
  exact poly_int_add (poly_pull a ext) (poly_int curr)

private theorem poly_scale (hn : Poly c n) : Poly c (fun i => scale (n i)) :=
  poly_int_add (poly_int hn) (poly_int_const c 1)

private theorem poly_lower (hn : Poly c n) : Poly c (fun i => lower (n i)) :=
  poly_int_neg (poly_scale hn)

private theorem poly_upper (hn : Poly c n) : Poly c (fun i => upper (n i)) :=
  poly_int_mul (poly_int_mul (poly_int_const c 2) (poly_int hn)) (poly_scale hn)

theorem poly_cells (hn : Poly c n) : Poly c (fun i => cells (n i)) := by
  have axis := poly_block (poly_lower hn) (poly_int_sub (poly_upper hn) (poly_int_const c 1))
  exact poly_product (tests_int c) (tests_int c) axis axis

theorem poly_nodes (hn : Poly c n) : Poly c (fun i => nodes (n i)) := by
  have axis := poly_block (poly_lower hn) (poly_upper hn)
  exact poly_product (tests_int c) (tests_int c) axis axis

theorem poly_alphabet (hn : Poly c n) : Poly c (fun i => alphabet (n i)) :=
  poly_product (tests_site c) (tests_int c) (poly_nodes hn)
    (poly_block (poly_int_const c (-2)) (poly_int_const c 2))

private theorem poly_halo_axis (hn : Poly c n) {x y : I → ℕ} (lo : Poly c x) (hi : Poly c y) :
    Poly c (fun i => block ((x i : ℤ)*scale (n i)-1) ((y i : ℤ)*scale (n i))) := by
  have spacing := poly_scale hn
  exact poly_block (poly_int_sub (poly_int_mul (poly_int lo) spacing) (poly_int_const c 1))
    (poly_int_mul (poly_int hi) spacing)

theorem poly_halo {R : I → Box ℕ} (hn : Poly c n)
    (xl : Poly c (fun i => (R i).x.lo)) (xh : Poly c (fun i => (R i).x.hi))
    (yl : Poly c (fun i => (R i).y.lo)) (yh : Poly c (fun i => (R i).y.hi)) :
    Poly c (fun i => halo (n i) (R i)) :=
  poly_product (tests_int c) (tests_int c) (poly_halo_axis hn xl xh) (poly_halo_axis hn yl yh)

private theorem poly_site_le {p q : I → Site} (h : Poly c p) (k : Poly c q) :
    Poly c (fun i => decide (p i ≤ q i)) :=
  poly_decide (poly_and (poly_int_le (poly_fst h) (poly_fst k))
    (poly_int_le (poly_snd h) (poly_snd k))) (fun _ => Iff.rfl)

theorem poly_decode {D : I → Code} (hn : Poly c n) (h : Poly c D) :
    Poly c (fun i => decode (n i) (D i)) := by
  refine poly_filter (tests_site c)
    (fun i (p : Site) => (∑ e ∈ D i, if e.1 ≤ p then e.2 else 0) = 1) (poly_cells hn) ?_
  intro J d r p ext _ curr
  have edgeTotal := poly_int_sum (fun j (e : Site × ℤ) => if e.1 ≤ p j then e.2 else 0)
    (poly_pull h ext) (fun sub _ e =>
      poly_if (poly_site_le (poly_fst e) (poly_pull curr sub)) (poly_snd e) (poly_int_const _ 0))
  exact poly_int_eq edgeTotal (poly_int_const d 1)

private theorem poly_west {p : I → Site} (h : Poly c p) : Poly c (fun i => west (p i)) :=
  poly_pair (poly_int_sub (poly_fst h) (poly_int_const c 1)) (poly_snd h)

private theorem poly_south {p : I → Site} (h : Poly c p) : Poly c (fun i => south (p i)) :=
  poly_pair (poly_fst h) (poly_int_sub (poly_snd h) (poly_int_const c 1))

private theorem poly_grid_bit {U : I → Finset Site} {p : I → Site} (h : Poly c U) (k : Poly c p) :
    Poly c (fun i => bit (U i) (p i)) :=
  poly_if (poly_mem (tests_site c) k h) (poly_int_const c 1) (poly_int_const c 0)

private theorem poly_grid_change {U : I → Finset Site} {p : I → Site} (h : Poly c U) (k : Poly c p) :
    Poly c (fun i => Lax610153.GridDescriptions.change (U i) (p i)) :=
  poly_int_sub (poly_int_sub (poly_grid_bit h k) (poly_grid_bit h (poly_west k)))
    (poly_int_sub (poly_grid_bit h (poly_south k)) (poly_grid_bit h (poly_west (poly_south k))))

theorem poly_count {U : I → Finset Site} (hn : Poly c n) (h : Poly c U) :
    Poly c (fun i => Lax610153.GridDescriptions.count (n i) (U i)) :=
  poly_sum (fun i p => (Lax610153.GridDescriptions.change (U i) p).natAbs) (poly_nodes hn)
    (fun ext _ p => poly_int_natAbs (poly_grid_change (poly_pull h ext) p))

end Lax610153Proofs
