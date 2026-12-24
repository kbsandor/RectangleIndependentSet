import Lax610153.TriangleGrid

namespace Lax610153Proofs
open Lax610153.CellGrid Lax610153.TriangleGrid

/-- The six incident triangles in cyclic order, starting with the
southeastern triangle of the square based at the vertex. -/
def starFace (p : Site) (i : Fin 6) : Triangle :=
  match i.val with
  | 0 => (p, false)
  | 1 => (p, true)
  | 2 => ((p.1-1,p.2), false)
  | 3 => ((p.1-1,p.2-1), true)
  | 4 => ((p.1-1,p.2-1), false)
  | _ => ((p.1,p.2-1), true)

/-- The link from each incident triangle to the next one. -/
def starLink (p : Site) (i : Fin 6) : Link :=
  match i.val with
  | 0 => (p, 0)
  | 1 => (p, 1)
  | 2 => ((p.1-1,p.2), 2)
  | 3 => ((p.1-1,p.2-1), 0)
  | 4 => ((p.1,p.2-1), 1)
  | _ => (p, 2)

theorem star_face_mem {a b : ℤ} {p : Site} (hp : p ∈ board a b) (i : Fin 6) :
    starFace p i ∈ faces a b ∧ p ∈ vertices (starFace p i) := by
  rcases p with ⟨x,y⟩
  simp [board,Finset.mem_product] at hp
  fin_cases i <;> norm_num [starFace,faces,Finset.mem_product,vertices,east,north] <;> omega

theorem star_faces_complete {t : Triangle} {p : Site} (hp : p ∈ vertices t) :
    ∃ i, t = starFace p i := by
  rcases p with ⟨x,y⟩
  rcases t with ⟨⟨a,b⟩,u⟩
  cases u
  · simp [vertices,east,north] at hp
    rcases hp with ⟨rfl,rfl⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨0,rfl⟩
    · refine ⟨4,?_⟩
      norm_num [starFace]
      omega
    · refine ⟨2,?_⟩
      norm_num [starFace]
      omega
  · simp [vertices,east,north] at hp
    rcases hp with ⟨rfl,rfl⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨1,rfl⟩
    · refine ⟨3,?_⟩
      norm_num [starFace]
      omega
    · refine ⟨5,?_⟩
      norm_num [starFace]
      omega

theorem star_links_distinct (p : Site) : Function.Injective (starLink p) := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | have kind := congrArg (fun e : Link => e.2.val) h
      have x := congrArg (fun e : Link => e.1.1) h
      have y := congrArg (fun e : Link => e.1.2) h
      norm_num [starLink] at kind <;> norm_num [starLink] at x <;>
        norm_num [starLink] at y <;> omega

theorem star_link_mem {a b : ℤ} {p : Site} (hp : p ∈ board a b) (i : Fin 6) :
    starLink p i ∈ links a b ∧ ((starLink p i).1 = p ∨ otherEnd (starLink p i) = p) := by
  rcases p with ⟨x,y⟩
  simp [board,Finset.mem_product] at hp
  have two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
  have two_ne_one : (2 : Fin 3) ≠ 1 := by decide
  fin_cases i <;>
    norm_num [starLink,links,Finset.mem_product,otherEnd,east,north,two_ne_zero,two_ne_one,
      Ne.symm two_ne_zero,Ne.symm two_ne_one] <;> omega

theorem star_link_faces (p : Site) (i : Fin 6) :
    (firstFace (starLink p i) = starFace p i ∧
      secondFace (starLink p i) = starFace p (i+1)) ∨
    (secondFace (starLink p i) = starFace p i ∧
      firstFace (starLink p i) = starFace p (i+1)) := by
  fin_cases i <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩

private theorem six_cycle_colors {C : Fin 6 → Prop} {E : Fin 6 → Link}
    (distinct : Function.Injective E) {omitLink : Link}
    (next : ∀ i, E i ≠ omitLink → (C i ↔ C (i+1))) (j : Fin 6) : C j ↔ C 0 := by
  classical
  by_cases omitted : ∃ i, E i = omitLink
  · obtain ⟨i,hi⟩ := omitted
    have keep (k : Fin 6) (different : k ≠ i) : E k ≠ omitLink :=
      fun eq => different (distinct (eq.trans hi.symm))
    fin_cases i
    all_goals
      try have e₀ : C 0 ↔ C 1 := next 0 (keep 0 (by decide))
      try have e₁ : C 1 ↔ C 2 := next 1 (keep 1 (by decide))
      try have e₂ : C 2 ↔ C 3 := next 2 (keep 2 (by decide))
      try have e₃ : C 3 ↔ C 4 := next 3 (keep 3 (by decide))
      try have e₄ : C 4 ↔ C 5 := next 4 (keep 4 (by decide))
      try have e₅ : C 5 ↔ C 0 := next 5 (keep 5 (by decide))
      fin_cases j <;> tauto
  · have e₀ : C 0 ↔ C 1 := next 0 (fun h => omitted ⟨0,h⟩)
    have e₁ : C 1 ↔ C 2 := next 1 (fun h => omitted ⟨1,h⟩)
    have e₂ : C 2 ↔ C 3 := next 2 (fun h => omitted ⟨2,h⟩)
    have e₃ : C 3 ↔ C 4 := next 3 (fun h => omitted ⟨3,h⟩)
    have e₄ : C 4 ↔ C 5 := next 4 (fun h => omitted ⟨4,h⟩)
    fin_cases j <;> tauto

/-- Removing at most one link from the six-triangle cycle preserves
agreement around every real vertex. The surrounding band supplies
all six triangles even at corners of the board. -/
theorem star_cycle {a b : ℤ} {p : Site} (hp : p ∈ board a b)
    (c : Triangle → Prop) (omitLink : Link)
    (equal : ∀ e ∈ links a b, e ≠ omitLink →
      (e.1 = p ∨ otherEnd e = p) → (c (firstFace e) ↔ c (secondFace e))) :
    ∀ t ∈ faces a b, p ∈ vertices t → ∀ u ∈ faces a b, p ∈ vertices u → (c t ↔ c u) := by
  have next (i : Fin 6) (present : starLink p i ≠ omitLink) :
      c (starFace p i) ↔ c (starFace p (i+1)) := by
    have mem := star_link_mem hp i
    have same := equal _ mem.1 present mem.2
    rcases star_link_faces p i with ⟨first,second⟩ | ⟨second,first⟩
    · simpa only [first,second] using same
    · simpa only [first,second] using same.symm
  intro t _ ht u _ hu
  obtain ⟨i,rfl⟩ := star_faces_complete ht
  obtain ⟨j,rfl⟩ := star_faces_complete hu
  exact (six_cycle_colors (star_links_distinct p) next i).trans
    (six_cycle_colors (star_links_distinct p) next j).symm

end Lax610153Proofs
