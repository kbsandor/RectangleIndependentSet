import Lax610153.GridCotree
import Lax610153Proofs.GridCount
import Lax610153Proofs.GridIncidence

namespace Lax610153Proofs

open Lax610153.CellGrid Lax610153.TriangleGrid Lax610153.GridCotree

/-- Each nonroot predecessor link has a unique higher endpoint, and the
seam is distinct from every predecessor link. Removing exactly those
links leaves one fewer link than there are faces. -/
theorem retained_card {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (R : CellTree a b) :
    (retained R).card + 1 = (faces a b).card := by
  classical
  let W := (board a b).erase R.root
  let edge (p : Site) := sideLink p (R.prev p)
  let high (e : Link) := if R.ht e.1 < R.ht (otherEnd e) then otherEnd e else e.1
  have endpoints (p : Site) (hp : p ∈ W) :=
    side_link (Finset.mem_of_mem_erase hp)
      (R.step p (Finset.mem_of_mem_erase hp) (Finset.mem_erase.mp hp).1).1
      (R.step p (Finset.mem_of_mem_erase hp) (Finset.mem_erase.mp hp).1).2.1
  have recover (p : Site) (hp : p ∈ W) : high (edge p) = p := by
    have height := (R.step p (Finset.mem_of_mem_erase hp) (Finset.mem_erase.mp hp).1).2.2
    change (if R.ht (edge p).1 < R.ht (otherEnd (edge p)) then otherEnd (edge p) else (edge p).1) = p
    rcases (endpoints p hp).2 with ⟨start, finish⟩ | ⟨start, finish⟩
    · change (edge p).1 = p at start
      change otherEnd (edge p) = R.prev p at finish
      rw [start, finish, if_neg (not_lt_of_ge height.le)]
    · change (edge p).1 = R.prev p at start
      change otherEnd (edge p) = p at finish
      rw [start, finish, if_pos height]
  have injection : Set.InjOn edge (W : Set Site) := by
    intro p hp q hq eq
    exact (recover p hp).symm.trans ((congrArg high eq).trans (recover q hq))
  obtain ⟨seamIn, seamOutside, _⟩ := seam_link ha hb
  have noSeam : seam ∉ W.image edge := by
    intro hit
    obtain ⟨p, hp, eq⟩ := Finset.mem_image.mp hit
    have hpBoard : p ∈ board a b := Finset.mem_of_mem_erase hp
    have startIn : (edge p).1 ∈ board a b := by
      rcases (endpoints p hp).2 with ⟨start, _⟩ | ⟨start, _⟩
      · change (edge p).1 = p at start
        rw [start]
        exact hpBoard
      · change (edge p).1 = R.prev p at start
        rw [start]
        exact (R.step p hpBoard (Finset.mem_erase.mp hp).1).1
    exact seamOutside (eq ▸ startIn)
  have removedSize : (removed R).card = (board a b).card := by
    change (insert seam (W.image edge)).card = _
    rw [Finset.card_insert_of_notMem noSeam, Finset.card_image_of_injOn injection]
    exact Finset.card_erase_add_one R.mem
  have included : removed R ⊆ links a b := by
    intro e he
    change e ∈ insert seam (W.image edge) at he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact seamIn
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      exact (endpoints p hp).1
  have partition : (retained R).card + (removed R).card = (links a b).card :=
    Finset.card_sdiff_add_card_eq_card included
  have count := grid_count ha hb
  omega

end Lax610153Proofs
