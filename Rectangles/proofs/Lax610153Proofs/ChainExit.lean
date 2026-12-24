import Lax610153Proofs.ChainGrowth
import Lax610153Proofs.Partner
import Lax610153Proofs.ExitBound
import Lax610153Proofs.ExceptionalCount
import Lax610153Proofs.SectorResults
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Every nonempty group of regular tiles has an outgoing contact

A maximal contact forces the incident tile in the increasing sector
to lie outside the group. This excludes a closed cycle without first
having to choose an orientation of the whole chain.
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}

variable {C : Set Cell}

theorem contact_exit (c : Plan B D M E F L) (ne : M.Nonempty) (hc : C.Nonempty)
    (sub : C ⊆ good B M E L F) :
    ∃ R ∈ C, ∃ Q ∈ (F : Set Cell) \ C, Join L R Q := by
  have fin : C.Finite := F.finite_toSet.subset fun _ hr => (sub hr).1
  have few : (ends C L).Finite :=
    (fin.prod (Set.finite_univ (α := Dir))).subset fun _ hz => ⟨hz.1,trivial⟩
  have any : (ends C L).Nonempty := by
    obtain ⟨R,hr⟩ := hc
    obtain ⟨a,_,_,mix,_⟩ := two_changes (good_two c ne (sub hr))
    exact ⟨⟨R,a⟩,hr,(mix a).mpr (Or.inl rfl)⟩
  let value (z : Incidence) := measureAt M (labelsOf (L z.1)) (corner z.1 z.2)
  obtain ⟨⟨R,d⟩,⟨hr,hd⟩,maximal⟩ := Set.exists_max_image _ value few any
  have reg := sub hr
  obtain ⟨w,hw,pt⟩ := (corner_mixed_iff c reg.1 d).mp hd
  change stopAt w = corner R d at pt
  let a := direction M (labelsOf (L R)) (stopAt w) w.tip.rod.bar.vertical
  obtain ⟨Q,⟨hq,eq⟩,_⟩ := incident_stop c hw a
  have mix := (corner_mixed_iff c hq _).mpr ⟨w,hw,eq.symm⟩
  have j : R ≠ Q → Join L R Q := fun neq =>
    ⟨neq,d,atStop w a,hd,mix,pt.symm.trans eq.symm⟩
  have out : Q ∉ C := by
    intro hq'
    have rg := sub hq'
    have labs : labelsOf (L R) = labelsOf (L Q) := by
      by_cases same : R = Q
      · rw [same]
      exact join_labels c reg.1 hq (good_two c ne reg) (good_two c ne rg) (j same)
    have go := stop_sign w a
    unfold a at go eq
    rw [labs] at go eq
    obtain ⟨e,he,lt⟩ := larger_contact c ne hw rg eq go
    have le := maximal ⟨Q,e⟩ ⟨hq',he⟩
    change measureAt M (labelsOf (L Q)) (corner Q e) ≤
      measureAt M (labelsOf (L R)) (corner R d) at le
    rw [labs,← pt] at le
    exact lt.not_ge le
  exact ⟨R,hr,Q,⟨hq,out⟩,j (fun same => out (same ▸ hr))⟩

theorem chain_exit (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) :
    ∃ R ∈ C, ∃ Q ∈ (F : Set Cell) \ good B M E L F, Join L R Q := by
  have sub : C ⊆ good B M E L F := by
    obtain ⟨R,_,rfl⟩ := hc
    exact fun _ hx => hx.1
  have any : C.Nonempty := by
    obtain ⟨R,hr,rfl⟩ := hc
    exact ⟨R,chain_self hr⟩
  obtain ⟨R,hr,Q,⟨hq,no⟩,j⟩ := contact_exit c ne any sub
  exact ⟨R,hr,Q,⟨hq,fun reg => no (chain_closed hc hr reg j)⟩,j⟩

theorem set_aside_bound (c : Plan B D M E F L) (ne : M.Nonempty) :
    ((F : Set Cell) \ good B M E L F).ncard ≤ 8 * M.ncard :=
  exception_count c.diagram c.spines c.done F L (tile_excess c ne).2.2
    (frame_incident c) (stop_cover c)

theorem chain_bound (c : Plan B D M E F L) (ne : M.Nonempty) :
    (chains (good B M E L F) (Join L)).ncard ≤ 32 * M.ncard := by
  have cost := chain_exit_bound (G := good B M E L F) (F := F) (L := L)
    (fun _ hr => hr.1) (fun _ hc => chain_exit c ne hc)
    (fun _ hr _ hq _ ht _ _ _ => unique_other c hr hq ht)
  have := set_aside_bound c ne
  omega

end Lax610153Proofs
