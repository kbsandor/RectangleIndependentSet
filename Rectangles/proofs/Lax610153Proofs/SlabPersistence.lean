import Lax610153.Overlay

/-!
# Earlier slabs retain their protected segments through every later movement
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines
open Lax610153.Levels Lax610153.StripSchedule Lax610153.Overlay

variable {ι : Type} {S : ι → Segment} {B : Cell} {m s : ℕ}

def laterImage (stages : List (Stage ι s)) (P : Region) : Region :=
  stages.foldl (fun Q w => shift w '' Q) P

private theorem remembered_slab {F : Finset Segment} {e : Segment} {v : Fin m} {G : ℕ}
    {H : Memory} {visits : List (Level S B m s × Sheet m s)} {ds : List ℕ}
    {D : List (Stage ι s)} (parts : Partitions F v G H visits ds D) (he : e ∈ F)
    {P : Region} (stored : P ∈ H.earlier) (inside : points e ⊆ interior P) :
    points e ⊆ interior (laterImage D P) := by
  classical
  induction parts generalizing P with
  | last => exact inside
  | @more H k l X Y d ds w tail rest here later ih =>
    have updated : shift w '' P ∈ w.next.earlier := by
      rw [here.memory]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ stored)
    exact ih updated (here.keep e he P stored inside)

theorem slab_persistence {F : Finset Segment} {e : Segment} {v : Fin m} {G : ℕ}
    {H : Memory} {visits : List (Level S B m s × Sheet m s)} {ds : List ℕ}
    {D : List (Stage ι s)} (parts : Partitions F v G H visits ds D) (he : e ∈ F)
    (all : ∀ w ∈ D, ∃ i ∈ w.strips, ∃ P ∈ w.slabs i, points e ⊆ interior P)
    (pre : List (Stage ι s)) (w : Stage ι s) (post : List (Stage ι s))
    (eq : D = pre ++ w :: post) :
    ∃ i ∈ w.strips, ∃ P ∈ w.slabs i, points e ⊆ interior (laterImage post P) := by
  classical
  induction parts generalizing pre w post with
  | last =>
    have member : w ∈ pre ++ w :: post := List.mem_append.mpr (Or.inr List.mem_cons_self)
    rw [← eq] at member
    exact (List.not_mem_nil member).elim
  | @more H k l X Y d ds cur tail rest here later ih =>
    cases pre with
    | nil =>
      have pair := List.cons.inj (show cur :: rest = w :: post from eq)
      obtain ⟨rfl, rfl⟩ := pair
      obtain ⟨i, hi, P, hP, inside⟩ := all cur List.mem_cons_self
      have stored : P ∈ cur.next.earlier := by
        rw [here.memory]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hP⟩)
      exact ⟨i, hi, P, hP, remembered_slab later he stored inside⟩
    | cons prev pre =>
      have restEq := (List.cons.inj (show cur :: rest = prev :: (pre ++ w :: post) from eq)).2
      exact ih (fun u hu => all u (List.mem_cons_of_mem _ hu)) pre w post restEq

end Lax610153Proofs
