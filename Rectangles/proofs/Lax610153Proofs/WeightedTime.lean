import Lax610153Proofs.RankedTime
import Lax610153Proofs.PolyAccuracy
import Lax610153Proofs.PolyWidth
import Lax610153Proofs.PolyRank
import Lax610153Proofs.PolyArray
import Lax610153Proofs.ScaledWeight
import Lax610153Proofs.InputLength

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength

open Lax610153.Ranking Lax610153.WeightedAlgorithm Lax610153.BinaryTime
open Lax610153.GridDescriptions Lax610153.Definitions Lax610153.Dissection
open Lax610153.Algorithm Lax610153.Tabulation

variable {I : Type} {c : Ctx I} {n W : I → ℕ} {a : I → Bool} {ε : I → ℚ}
    {v : ∀ i, Fin (n i) → ℚ} {B : ∀ i, Fin (n i) → Box ℚ}

theorem accuracy_width_ge_two (ε : ℚ) : 2 ≤ width (accuracy ε) := by
  have pos : 0 < accuracy ε := Nat.one_pos.trans_le (le_max_left _ _)
  unfold width
  dsimp only
  apply Nat.le_self_pow (by positivity)

theorem scaled_same {A : I → Type} [∀ i, Data (A i)] {x y : ∀ i, A i} {f:I→ℕ}
    (h : Scaled c f x) (e : ∀ i, x i = y i) : Scaled c f y :=
  funext e ▸ h

/-- Precompute the ranked rows and scaled weights together. The subsequent
program reads these lists from its tape, including during the mask scan. -/
theorem prepared_time_of_ranked_proper (pn : Poly c n)
    (pc : Poly c (fun i => min (n i+1) (W i)))
    (pa : Poly c a) (pb : Access c B) (pv : Access c v)
    (properR : ∀ i j, proper (rankBox (a i) (B i) j)) (nn : ∀ i j, 0 ≤ v i j)
    (large : ∀ i, 2 ≤ W i)
    (capacity : ∀ i, W i ≤ n i → n i ^ W i ≤ c.base i) :
    Scaled c (fun i => scans (n i) (W i))
      (fun i => run (enumerate (rankBox (a i) (B i)) (W i)) (W i)
        (graph (rankBox (a i) (B i))) (cleared (v i))) := by
  let R := fun i => rankBox (a i) (B i)
  let V := fun i j => Bin.mk ((integral (v i)).get j).natAbs
  have rank : Access c R := poly_rankBox (R:=B) pn pa pb
  have scale : Access c V := poly_scaled_access (w:=v) pn pv nn
  have build := poly_pair (poly_tabulate (f:=R) pn rank) (poly_tabulate (f:=V) pn scale)
  refine scaled_bind (fun i => scans_pos _ _) build ?_
  intro J d r e read
  have arr : Access d (fun j => R (r j)) :=
    poly_array (f:=fun j => R (r j)) (poly_fst read)
  have vals : Access d (fun j => V (r j)) :=
    poly_array (f:=fun j => V (r j)) (poly_snd read)
  refine ranked_time (W:=fun j => W (r j)) (R:=fun j => R (r j))
    (w:=fun j => cleared (v (r j))) (poly_pull pn e) (poly_pull pc e) arr
    (fun j => properR (r j)) (fun j => large (r j))
    (fun j le => (capacity _ le).trans_eq (e.same j).symm) ?_
  intro K z u x y g px py
  exact poly_weight_lt (v:=fun k => v (r (u k))) (fun t a => vals (ext_trans g t) a)
    (fun k => nn _) px py

theorem prepared_time (pn : Poly c n)
    (pc : Poly c (fun i => min (n i+1) (W i)))
    (pa : Poly c a) (pb : Access c B) (pv : Access c v)
    (properB : ∀ i j, proper (B i j)) (nn : ∀ i j, 0 ≤ v i j)
    (large : ∀ i, 2 ≤ W i)
    (capacity : ∀ i, W i ≤ n i → n i ^ W i ≤ c.base i) :
    Scaled c (fun i => scans (n i) (W i))
      (fun i => run (enumerate (rankBox (a i) (B i)) (W i)) (W i)
        (graph (rankBox (a i) (B i))) (cleared (v i))) :=
  prepared_time_of_ranked_proper pn pc pa pb pv
    (fun i => rank_proper (a i) (B i) (properB i)) nn large capacity

theorem algorithm_time (h : Poly c (fun i =>
    (n i,a i,ε i,List.ofFn (fun j => (B i j,v i j)))))
    (pos : ∀ i, 0 < ε i) (properB : ∀ i j, proper (B i j)) (nn : ∀ i j, 0 ≤ v i j)
    (capacity : ∀ i, width (accuracy (ε i)) ≤ n i →
      n i ^ width (accuracy (ε i)) ≤ c.base i) :
    Scaled c (fun i => scans (n i) (width (accuracy (ε i))))
      (fun i => independentSet (ε i) (a i) (B i) (v i)) := by
  have pn := poly_fst h
  have pa := poly_fst (poly_snd h)
  have pe := poly_fst (poly_snd (poly_snd h))
  have pw := poly_cappedWidth (k := fun i => accuracy (ε i)) pn (poly_rounded pn pe pos)
  simp only [capped_width] at pw
  have rows : Access c (fun i j => (B i j,v i j)) :=
    poly_array (f:=fun i j => (B i j,v i j)) (poly_snd (poly_snd (poly_snd h)))
  have pb : Access c B := fun e x => poly_fst (rows e x)
  have pv : Access c v := fun e x => poly_snd (rows e x)
  have r := prepared_time (B:=B) (v:=v) pn pw pa pb pv properB nn
    (fun i => accuracy_width_ge_two (ε i)) capacity
  exact scaled_same r (fun i =>
    (rectangles_eq (a i) (B i) (cleared (v i)) (accuracy (ε i))).symm)

end Lax610153Proofs
