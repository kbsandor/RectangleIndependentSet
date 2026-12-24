import Lax610153.Orders
import Lax610153Proofs.CornerSum
import Lax610153Proofs.CornerCarriers
import Lax610153Proofs.ChainCount

namespace Lax610153Proofs
open Lax610153.Atlas Lax610153.Patterns Lax610153.Orders Lax610153.Tiling
open Lax610153.Rotate Lax610153.Extensions Lax610153.Groups Lax610153.Sectors Lax610153.Mixed

variable {B R Q : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell} {L : Cell → Labels}

theorem pair_labels {l : Labels} (two : mixed l = 2) {d : Dir} (hd : MixedAt l d) :
    labelsOf l = pairAt l d := by
  obtain ⟨a, b, _, classified, support⟩ := two_changes two
  have ha : MixedAt l a := (classified a).mpr (Or.inl rfl)
  unfold pairAt
  rw [← mixed_pair two ha hd]
  apply Set.Subset.antisymm
  · rintro n ⟨e, rfl | rfl⟩
    · exact (support e).1
    · exact (support e).2
  · intro n hn
    exact ⟨a, by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hn⟩

theorem join_labels (c : Plan B D M E F L) (hr : R ∈ F) (hq : Q ∈ F)
    (tr : mixed (L R) = 2) (tq : mixed (L Q) = 2) (a : Join L R Q) :
    labelsOf (L R) = labelsOf (L Q) := by
  obtain ⟨_, d, e, hd, he, eq⟩ := a
  have rt := (c.tiles R).mp hr
  have qt := (c.tiles Q).mp hq
  have rc := corner_carriers rt (c.labels R rt) d
  have qc := corner_carriers qt (c.labels Q qt) e
  rw [← eq] at qc
  rw [pair_labels tr hd, pair_labels tq he]
  unfold pairAt
  rw [carrier_unique c.diagram rc.1 qc.1, carrier_unique c.diagram rc.2 qc.2]

theorem chain_labels (c : Plan B D M E F L) {G C : Set Cell} (sub : G ⊆ (F : Set Cell))
    (two : ∀ R ∈ G, mixed (L R) = 2) (hc : C ∈ chains G (Join L)) :
    ∀ R ∈ C, ∀ Q ∈ C, labelsOf (L R) = labelsOf (L Q) :=
  chain_constant hc (fun R => labelsOf (L R))
    (fun R hr Q hq j => join_labels c (sub hr) (sub hq) (two R hr) (two Q hq) j)

end Lax610153Proofs
