import Lax610153Proofs.RodSwap

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Combs Lax610153.Regions Lax610153.Extensions

variable {B : Box ℝ} {D : Set Rod} {E : Set Stroke} {e f : Tip} {w : Stroke}
open Lax610153.Rotate

theorem spines_empty : SpinesOf ∅ ∅ :=
  ⟨Set.Subset.refl _, Set.injOn_empty _, fun _ h => h.elim⟩

theorem spines_flip {M : Set Rod} (h : SpinesOf D M) :
    SpinesOf (flipRod '' D) (flipRod '' M) := by
  refine ⟨Set.image_mono h.sub,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ eq
    exact congrArg flipRod (h.labels hi hj eq)
  · rintro _ ⟨i,hi,rfl⟩
    obtain ⟨j,hj,lab,dir⟩ := h.tooth i hi
    refine ⟨flipRod j,Set.mem_image_of_mem _ hj,lab,?_⟩
    rcases dir with eq | ne
    · exact Or.inl (congrArg flipRod eq)
    · right
      intro opp
      apply ne
      change (!i.bar.vertical) = (!j.bar.vertical) at opp
      simpa using congrArg Bool.not opp

theorem spines_add {ι : Type} {S : ι → Segment} {A : Finset ι} {n : ℕ}
    {l r y : ℝ} (lt : l < r) (new : ∀ i ∈ D, i.label ≠ n) :
    Keeps D (D ∪ batch S (crossings S A l r y) n (spine l r y lt)) := by
  intro M h
  let c : Rod := ⟨n,spine l r y lt⟩
  refine ⟨insert c M,Set.subset_insert _ _,⟨?_,?_,?_⟩⟩
  · rintro i (eq | hi)
    · exact Or.inr (Or.inl eq)
    · exact Or.inl (h.sub hi)
  · rintro i (rfl | hi) j (rfl | hj) eq
    · rfl
    · exact (new j (h.sub hj) eq.symm).elim
    · exact (new i (h.sub hi) eq).elim
    · exact h.labels hi hj eq
  · rintro i (hi | hi)
    · obtain ⟨j,hj,rest⟩ := h.tooth i hi
      exact ⟨j, Set.mem_insert_of_mem _ hj, rest⟩
    refine ⟨c,Set.mem_insert _ _,?_⟩
    rcases hi with rfl | ⟨j,hj,rfl⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl,Or.inr (by
        change (S j).vertical ≠ false
        simp [(mem_crossings.mp hj).2.1])⟩

theorem keeps_flip {F : Set Rod} (k : Keeps (flipRod '' D) F) :
    Keeps D (flipRod '' F) := by
  intro M h
  obtain ⟨N,sub,s⟩ := k _ (spines_flip h)
  exact ⟨flipRod '' N,fun i hi => ⟨flipRod i,sub (Set.mem_image_of_mem _ hi),flipRod_twice i⟩,spines_flip s⟩

theorem keeps_trans {F T : Set Rod} (k : Keeps D F) (k' : Keeps F T) : Keeps D T := by
  intro M h
  obtain ⟨N,s,n⟩ := k M h
  obtain ⟨R,t,r⟩ := k' N n
  exact ⟨R,s.trans t,r⟩

end Lax610153Proofs
