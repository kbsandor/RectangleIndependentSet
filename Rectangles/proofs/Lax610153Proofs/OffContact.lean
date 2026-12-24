import Lax610153.Sectors
import Lax610153Proofs.MixedResults

/-!
# Intersections of the completed lines

An open extension cannot create any intersection with an earlier
line. The starting point of a stroke is already on its original rod.
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}

theorem extended_wall (hi : i ∈ D) (a : p ∈ extended i E) : p ∈ walls B D E := by
  rcases a with s | f
  · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨i,hi,s⟩))
  obtain ⟨u,hu,hp⟩ := Set.mem_iUnion₂.mp f
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨u,hu.1,hp⟩)

private theorem new_piece (nw : p ∉ endpoints (insert w E))
    (a : p ∈ extended i (insert w E)) :
    p ∈ extended i E ∨ (i = w.tip.rod ∧ ∃ t ∈ Set.Ioo 0 w.len, ray w.tip t = p) := by
  rcases a with r | f
  · exact Or.inl (Or.inl r)
  obtain ⟨u,⟨hu,eq⟩,hp⟩ := Set.mem_iUnion₂.mp f
  rcases hu with rfl | hu
  · obtain ⟨t,ht,rfl⟩ := hp
    subst i
    rcases ht.1.eq_or_lt with hz | pos
    · subst t
      exact Or.inl (Or.inl (ray_origin _))
    have lt := ht.2.lt_of_ne (fun he => nw ⟨_,Set.mem_insert _ _,by rw [he]⟩)
    exact Or.inr ⟨rfl,t,⟨pos,lt⟩,rfl⟩
  · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨u,⟨hu,eq⟩,hp⟩))

theorem off_stop_lines (h : Diagram B D) (hist : Drawn B D E)
    (hi : i ∈ D) (hj : j ∈ D) (ne : i ≠ j) (nw : p ∉ endpoints E)
    (a : p ∈ extended i E) (b : p ∈ extended j E) :
    p ∈ points i.bar ∧ p ∈ points j.bar := by
  induction hist with
  | start => simpa [extended] using And.intro a b
  | @next F w _ he _ hw ih =>
    have clear : (∃ t ∈ Set.Ioo 0 w.len, ray w.tip t = p) → p ∉ walls B D F := by
      rintro ⟨t,ht,rfl⟩
      exact first_clear h he hw t ht
    rcases new_piece nw a with ai | ⟨ea,na⟩ <;>
      rcases new_piece nw b with bj | ⟨eb,nb⟩
    · exact ih (fun ⟨v,hv,eq⟩ => nw ⟨v,Set.mem_insert_of_mem _ hv,eq⟩) ai bj
    · exact (clear nb (extended_wall hi ai)).elim
    · exact (clear na (extended_wall hj bj)).elim
    · exact (ne (ea.trans eb.symm)).elim

theorem off_stop_rim (h : Diagram B D) (hist : Drawn B D E)
    (hi : i ∈ D) (a : p ∈ extended i E) (nw : p ∉ endpoints E) : p ∈ openBox B := by
  rcases a with r | f
  · exact h.inside i hi r
  obtain ⟨v,⟨hv,_⟩,t,ht,rfl⟩ := Set.mem_iUnion₂.mp f
  obtain ⟨_,_,_,he,_,hf⟩ := drawn_first hist hv
  have lt := ht.2.lt_of_ne (fun eq => nw ⟨v,hv,by rw [eq]⟩)
  exact (first_within_frame h he hf).2 _ ⟨ht.1,lt⟩

theorem different_meet_stop (h : Diagram B D) (hist : Drawn B D E)
    (hi : i ∈ D) (hj : j ∈ D) (a : p ∈ extended i E) (b : p ∈ extended j E)
    (ne : i.label ≠ j.label) : p ∈ endpoints E := by
  by_contra nw
  obtain ⟨ha,hb⟩ := off_stop_lines h hist hi hj (fun e => ne (congrArg Rod.label e)) nw a b
  exact Set.disjoint_left.mp (h.apart i hi j hj ne) ha hb

theorem mixed_carriers_stop (h : Diagram B D) (hist : Drawn B D E)
    {u v : Option ℕ} (a : Carrier B D E p false u) (b : Carrier B D E p true v)
    (ne : u ≠ v) : p ∈ endpoints E := by
  cases u <;> cases v
  · exact (ne rfl).elim
  · obtain ⟨j,hj,_,_,bj⟩ := b
    by_contra nw
    have y := (off_stop_rim h hist hj bj nw).2
    change p.2 = B.y.lo ∨ p.2 = B.y.hi at a
    exact a.elim y.1.ne' y.2.ne
  · obtain ⟨i,hi,_,_,ai⟩ := a
    by_contra nw
    have x := (off_stop_rim h hist hi ai nw).1
    change p.1 = B.x.lo ∨ p.1 = B.x.hi at b
    exact b.elim x.1.ne' x.2.ne
  · obtain ⟨i,hi,_,rfl,ai⟩ := a
    obtain ⟨j,hj,_,rfl,bj⟩ := b
    exact different_meet_stop h hist hi hj ai bj (fun e => ne (congrArg some e))

end Lax610153Proofs
