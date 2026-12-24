import Lax610153Proofs.ArmSupport
import Lax610153Proofs.JumpInterval
import Lax610153Proofs.PortInterval
import Lax610153Proofs.PortPattern
import Lax610153Proofs.PortLabel
import Lax610153Proofs.PortApart

/-!
# Ports of a chain

Project every pair of mixed contacts on the candidate spine. The
resulting intervals join continuously. The tiles which do not reach
this spine project to singletons. Since the union of the actual tile
sides is closed, deleting those finitely many points leaves no gap.
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}
variable {C : Set Cell} {x t : ℝ}

theorem regular_sub (hc : C ∈ chains (good B M E L F) (Join L)) :
    C ⊆ good B M E L F := by
  obtain ⟨_,_,rfl⟩ := hc
  exact fun _ h => h.1

theorem port_label (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hi : i ∈ ports C M)
    (hr : R ∈ C) : some i.label ∈ labelsOf (L R) := by
  obtain ⟨im,_,Q,hq,face,_⟩ := hi
  obtain ⟨d,eq⟩ := (faces_iff c (regular_sub hc hq).1 im).mp face
  have same := chain_labels c (G := good B M E L F) (fun _ h => h.1)
    (fun _ h => good_two c ne h) hc R hr Q hq
  rw [same,← eq]
  exact ⟨d,by cases i.bar.vertical <;> simp [nameAt]⟩

theorem ports_bound (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) : (ports C M).ncard ≤ 2 := by
  have any : C.Nonempty := (grouped_tiling c).nonempty C (Or.inl hc)
  obtain ⟨R,hr⟩ := any
  have two := good_two c ne (regular_sub hc hr)
  obtain ⟨d,_,_,classify,_⟩ := two_changes two
  have eq := pair_labels two ((classify d).mpr (Or.inl rfl))
  have fin : (labelsOf (L R)).Finite := by
    rw [eq]
    exact (Set.finite_singleton _).insert _
  have inj : Set.InjOn (fun i : Rod => some i.label) (ports C M) :=
    fun _ hi _ hj h => c.spines.labels hi.1 hj.1 (Option.some.inj h)
  have le := Set.ncard_le_ncard_of_injOn _ (fun _ hi => port_label c ne hc hi hr) inj fin
  rw [eq] at le
  exact le.trans (Set.ncard_pair (show horizontal (L R) d ≠ vertical (L R) d from
    (classify d).mpr (Or.inl rfl))).le

theorem port_interval (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hi : i ∈ ports C M) :
    ∃ l r, l < r ∧ port C i = Set.Icc l r := by
  let v := i.bar.vertical
  let J := ⋃ R ∈ C, jump R (L R) v
  let H := (fun z : Incidence => coord (corner z.1 z.2) (!v)) '' allCorners F
  have sub := block_sub c (Or.inl hc)
  have fin := F.finite_toSet.subset sub
  have small : H.Finite := (F.finite_toSet.prod (Set.finite_univ (α := Dir))).image _
  have ord : J.OrdConnected := jump_interval hc (fun _ hr => good_two c ne hr) v
  have size (R) (hr : R ∈ C) := ((c.tiles R).mp (sub hr)).size
  have step (R) (hr : R ∈ C) :
      (Faces R i ∧ jump R (L R) v = spanOf R v) ∨
      (¬Faces R i ∧ jump R (L R) v ⊆ H) := by
    have rg := regular_sub hc hr
    have two := good_two c ne rg
    obtain ⟨d,e,de,cl,_⟩ := two_changes two
    have hd := (cl d).mpr (Or.inl rfl)
    have he := (cl e).mpr (Or.inr rfl)
    have eq := (faces_iff c rg.1 hi.1).trans (port_pattern c.spines hi.1
      (size R hr) (good_rule c rg) two (port_label c ne hc hi hr) hd he de)
    have proj := jump_span (v := v) (size R hr) two hd he de
    by_cases same : sign d (!v) = sign e (!v)
    · refine Or.inr ⟨fun yes => eq.mp yes same,?_⟩
      rw [proj.2 same]
      exact Set.singleton_subset_iff.mpr ⟨⟨R,d⟩,⟨rg.1,trivial⟩,rfl⟩
    · exact Or.inl ⟨eq.mpr same,proj.1 same⟩
  refine port_ends fin size hi.2 (fill_finite_gaps (port_closed fin i) ord small ?_ ?_)
  · rintro t ⟨R,hr,face,hs⟩
    obtain ⟨_,eq⟩ := (step R hr).resolve_right (fun b => b.1 face)
    exact Set.mem_iUnion₂.mpr ⟨R,hr,eq.symm ▸ hs⟩
  · intro t ht
    obtain ⟨R,hr,hj⟩ := Set.mem_iUnion₂.mp ht
    rcases step R hr with ⟨face,eq⟩ | ⟨_,sb⟩
    · exact Or.inl ⟨R,hr,face,eq ▸ hj⟩
    · exact Or.inr (sb hj)

theorem port_one_side (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hi : i ∈ ports C M) :
    (∀ R ∈ C, positive i R) ∨ (∀ R ∈ C, negative i R) := by
  obtain ⟨R,hr⟩ := (grouped_tiling c).nonempty C (Or.inl hc)
  exact chain_bank c ne hc hi.1 hr (port_label c ne hc hi hr)

end Lax610153Proofs
