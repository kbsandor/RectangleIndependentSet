import Lax610153Proofs.ExtendColors
import Lax610153Proofs.PartitionFlux
import Lax610153.IndexTree

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridIndex Lax610153.IndexTree
variable {fixed : Site → Prop} {label c d : Site → Color} {W : Finset Site}

theorem index_independent (short : allShort (edge W) fixed label)
    (hc : compatible (edge W) fixed label c) (hd : compatible (edge W) fixed label d) :
    circulation W c = circulation W d := by
  obtain ⟨φ,v⟩ := change_of_colors (edge_swap W) short hc hd
  exact flux_congr W (fun p => jump (c p) (c (east p))) (fun p => jump (c p) (c (north p)))
    (fun p => jump (d p) (d (east p))) (fun p => jump (d p) (d (north p))) φ
    (fun p e => v _ _ (.inl ⟨e,rfl⟩)) (fun p e => v _ _ (.inr (.inr (.inl ⟨e,rfl⟩))))

theorem index_partition {α : Type} (J : Finset α) (A : α → Finset Site)
    (apart : (J : Set α).PairwiseDisjoint A)
    (short : allShort (skeleton J A) fixed label)
    (hc : compatible (edge (J.biUnion A)) fixed label c)
    (zero : ∀ i ∈ J, ∀ d, compatible (edge (A i)) fixed label d → circulation (A i) d = 0) :
    circulation (J.biUnion A) c = 0 := by
  have sym : ∀ x y, skeleton J A x y → skeleton J A y x := by
    rintro x y ⟨i,hi,e⟩
    exact ⟨i,hi,edge_swap _ _ _ e⟩
  obtain ⟨d,hd⟩ := extend_colors sym short
  have sub : ∀ x y, edge (J.biUnion A) x y → skeleton J A x y := fun _ _ => edge_children J A
  have whole : compatible (edge (J.biUnion A)) fixed label d :=
    ⟨hd.1,fun _ _ e => hd.2 _ _ (sub _ _ e)⟩
  have unique := index_independent (fun x y h => short x y (joined_mono sub h)) hc whole
  rw [unique,circulation_sum J A d apart]
  exact Finset.sum_eq_zero fun i hi => zero i hi d ⟨hd.1,fun _ _ e => hd.2 _ _ ⟨i,hi,e⟩⟩

theorem index_two {L R : Finset Site} (apart : Disjoint L R)
    (short : allShort (fun p q => edge L p q ∨ edge R p q) fixed label)
    (hc : compatible (edge (L ∪ R)) fixed label c)
    (left : ∀ d, compatible (edge L) fixed label d → circulation L d = 0)
    (right : ∀ d, compatible (edge R) fixed label d → circulation R d = 0) :
    circulation (L ∪ R) c = 0 := by
  let J := ({L,R} : Finset (Finset Site))
  have union : J.biUnion id = L ∪ R := by simp [J]
  rw [←union] at hc ⊢
  have dis : (J : Set (Finset Site)).PairwiseDisjoint id := by
    intro X hx Y hy ne
    simp only [J,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (ne rfl).elim
    · exact apart
    · exact apart.symm
    · exact (ne rfl).elim
  have sub : ∀ x y, skeleton J id x y → edge L x y ∨ edge R x y := by
    rintro x y ⟨S,hs,e⟩
    simp only [J,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact Or.inl e
    · exact Or.inr e
  apply index_partition J id dis (fun x y h => short x y (joined_mono sub h)) hc
  intro S hs
  simp only [J,Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact left
  · exact right

private theorem cell_zero (a b c d : Color) (ab : near a b) (bc : near b c)
    (cd : near c d) (da : near d a) (one : near a c ∨ near b d) :
    jump a b + jump b c - jump d c - jump a d = 0 := by
  rcases one with ac | bd
  · have u := jump_triangle _ _ _ ab bc ac
    have v := jump_triangle _ _ _ (near_symm da) (near_symm cd) ac
    omega
  · have u := jump_triangle _ _ _ ab bd (near_symm da)
    have v := jump_triangle _ _ _ bd (near_symm cd) bc
    omega

/-- A nonzero last cell would have two opposite colors along both
diagonals. A free corner would connect two of those opposite colors. -/
theorem index_cell (p : Site)
    (flat : fixed p → fixed (east p) → fixed (east (north p)) → fixed (north p) →
      near (label p) (label (east (north p))) ∨ near (label (east p)) (label (north p)))
    (short : allShort (edge {p}) fixed label)
    (hc : compatible (edge {p}) fixed label c) :
    circulation {p} c = 0 := by
  have ab : edge {p} p (east p) := .inl ⟨by simp [Prod.ext_iff,hor],rfl⟩
  have bc : edge {p} (east p) (east (north p)) :=
    .inr (.inr (.inl ⟨by simp [Prod.ext_iff,ver,east],rfl⟩))
  have dc : edge {p} (north p) (east (north p)) := .inl ⟨by simp [Prod.ext_iff,hor,north],rfl⟩
  have ad : edge {p} p (north p) := .inr (.inr (.inl ⟨by simp [Prod.ext_iff,ver],rfl⟩))
  have turn {x y z : Site} (f : ¬fixed x) (e : edge {p} x y) (g : edge {p} x z) :
      near (c y) (c z) := by
    by_cases a : fixed y
    · by_cases b : fixed z
      · rw [hc.1 _ a,hc.1 _ b]
        exact short y z (.inr ⟨x,f,⟨a,x,.refl,e⟩,⟨b,x,.refl,g⟩⟩)
      · rw [← (hc.2 _ _ g).2 f b]; exact near_symm (hc.2 _ _ e).1
    · rw [← (hc.2 _ _ e).2 f a]; exact (hc.2 _ _ g).1
  unfold circulation
  rw [Finset.sum_singleton]
  apply cell_zero _ _ _ _ (hc.2 _ _ ab).1 (hc.2 _ _ bc).1
    (near_symm (hc.2 _ _ dc).1) (near_symm (hc.2 _ _ ad).1)
  by_cases a : fixed p
  · by_cases b : fixed (east p)
    · by_cases d : fixed (north p)
      · by_cases g : fixed (east (north p))
        · rw [hc.1 _ a,hc.1 _ b,hc.1 _ g,hc.1 _ d]
          exact flat a b g d
        · exact .inr (turn g (edge_swap _ _ _ bc) (edge_swap _ _ _ dc))
      · exact .inl (turn d (edge_swap _ _ _ ad) dc)
    · exact .inl (turn b (edge_swap _ _ _ ab) bc)
  · exact .inr (turn a ab ad)

end Lax610153Proofs
