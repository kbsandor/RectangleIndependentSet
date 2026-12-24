import Lax610153.GridNetwork
import Lax610153Proofs.ShortConnections
import Lax610153Proofs.GridPaths

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.GridNetwork

private def incidentFree (G : Site → Site → Prop) (fixed : Site → Prop) (x y : Site) :=
  G x y ∧ (¬fixed x ∨ ¬fixed y)

private theorem lift_free_steps {G : Site → Site → Prop} {fixed : Site → Prop}
    {p q : Site} (h : freeSteps G fixed p q) :
    freeSteps (incidentFree G fixed) fixed p q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact ih.tail ⟨⟨step.1,Or.inl step.2.1⟩,step.2⟩

private theorem lift_contact {G : Site → Site → Prop} {fixed : Site → Prop} {z p : Site}
    (free : ¬fixed z) (h : contact G fixed z p) :
    contact (incidentFree G fixed) fixed z p := by
  obtain ⟨fixedP,y,path,link⟩ := h
  have yFree : ¬fixed y := by
    cases path with
    | refl => exact free
    | tail _ step => exact step.2.2
  exact ⟨fixedP,y,lift_free_steps path,link,Or.inl yFree⟩

private theorem axes_join {X Y : Finset ℤ} {x y z : Site}
    (first : usesAxes X Y x y) (second : usesAxes X Y y z)
    (line : x.1 = y.1 ∧ y.1 = z.1 ∨ x.2 = y.2 ∧ y.2 = z.2) :
    usesAxes X Y x z := by
  rcases line with ⟨xy,yz⟩ | ⟨xy,yz⟩
  · rcases first with ⟨_, inX⟩ | ⟨firstY, inY⟩
    · exact Or.inl ⟨xy.trans yz,inX⟩
    · rcases second with ⟨_, inX⟩ | ⟨secondY, _⟩
      · exact Or.inl ⟨xy.trans yz,xy.symm ▸ inX⟩
      · exact Or.inr ⟨firstY.trans secondY,inY⟩
  · rcases first with ⟨firstX, inX⟩ | ⟨_, inY⟩
    · rcases second with ⟨secondX, _⟩ | ⟨_, inY⟩
      · exact Or.inl ⟨firstX.trans secondX,inX⟩
      · exact Or.inr ⟨xy.trans yz,xy.symm ▸ inY⟩
    · exact Or.inr ⟨xy.trans yz,inY⟩

/-- A connection through a free component can be shortened on the
network's support lines while remaining inside its sparse region. -/
theorem network_path {ι : Type} {S : ι → Segment} {T : Finset ι} {f g : ℤ → ℝ}
    {k : ℕ} {W : Finset Site} {G : Site → Site → Prop} {fixed : Site → Prop}
    (hf : StrictMono f) (hg : StrictMono g) (net : Network f g W S T k G)
    (boundary : ∀ x y, edge W x y → fixed x ∧ fixed y)
    (L : Site → Site → Prop)
    (merge : ∀ x y z, L x y → L y z → ¬fixed y →
      (x.1 = y.1 ∧ y.1 = z.1 ∨ x.2 = y.2 ∧ y.2 = z.2) → L x z)
    (base : ∀ x y, G x y → (¬fixed x ∨ ¬fixed y) → L x y)
    {p q : Site} (connect : ∃ z, ¬fixed z ∧ contact G fixed z p ∧ contact G fixed z q)
    (ne : p ≠ q) :
    ∃ Z : Region, sparse S T Z ∧ ∃ m ≤ (k+3)^2+1, ∃ x : ℕ → Site,
      x 0 = p ∧ x m = q ∧ (∀ i < m, L (x i) (x (i+1)) ∧
        Set.uIcc (node f g (x i)) (node f g (x (i+1))) ⊆ Z) ∧
        ∀ i, 0 < i → i < m → ¬fixed (x i) := by
  obtain ⟨X,Y,Z,xSmall,ySmall,sparseZ,supported⟩ := net.support
  let L' (x y : Site) := L x y ∧ usesAxes X Y x y ∧ Set.uIcc (node f g x) (node f g y) ⊆ Z
  have sym (x y : Site) (h : incidentFree G fixed x y) : incidentFree G fixed y x :=
    ⟨net.sym x y h.1,h.2.symm⟩
  have initial (x y : Site) (h : incidentFree G fixed x y) : L' x y := by
    refine ⟨base x y h.1 h.2, supported x y h.1 (fun bad => ?_)⟩
    obtain ⟨fx,fy⟩ := boundary x y bad
    exact h.2.elim (fun absent => absent fx) (fun absent => absent fy)
  have combine (x y z : Site) (u : L' x y) (v : L' y z) (free : ¬fixed y)
      (line : x.1 = y.1 ∧ y.1 = z.1 ∨ x.2 = y.2 ∧ y.2 = z.2) : L' x z :=
    ⟨merge x y z u.1 v.1 free line, axes_join u.2.1 v.2.1 line,
      (join_axis hf hg line).trans (Set.union_subset u.2.2 v.2.2)⟩
  obtain ⟨z,free,left,right⟩ := connect
  have joinedFree : joined (incidentFree G fixed) fixed p q :=
    Or.inr ⟨z,free,lift_contact free left,lift_contact free right⟩
  obtain ⟨m,count,x,first,last,steps,middle⟩ := short_connections
    (incidentFree G fixed) fixed sym X Y L' initial (fun _ _ h => h.2.1) combine joinedFree ne
  refine ⟨Z,sparseZ,m,count.trans ?_,x,first,last,fun i hi => ⟨(steps i hi).1,(steps i hi).2.2⟩,middle⟩
  simpa only [pow_two] using Nat.add_le_add_right (Nat.mul_le_mul xSmall ySmall) 1

end Lax610153Proofs
