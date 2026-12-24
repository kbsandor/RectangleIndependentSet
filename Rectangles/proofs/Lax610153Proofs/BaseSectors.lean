import Lax610153.Sectors
import Lax610153Proofs.MixedResults

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors

variable {B : Box ℝ} {D M : Set Rod} {i j : Rod} {p : Point}

theorem tooth_direction (m : SpinesOf D M) (hi : i ∈ D \ M)
    (hj : j ∈ M) (same : i.label = j.label) : i.bar.vertical ≠ j.bar.vertical := by
  obtain ⟨k, hk, hlabel, hdir⟩ := m.tooth i hi.1
  have hkj : k = j := m.labels hk hj (hlabel.symm.trans same)
  subst k
  exact hdir.resolve_left (fun eq => hi.2 (eq.symm ▸ hj))

private theorem cross_along {s t : Segment} (h : s.vertical ≠ t.vertical) :
    along s t.level = along t s.level := by
  cases hs : s.vertical <;> cases ht : t.vertical <;> simp_all [along]

private theorem cross_coordinate {s t : Segment} {x y : ℝ}
    (h : s.vertical ≠ t.vertical) (eq : along s x = along t y) : x = t.level := by
  exact (along_cross eq).resolve_left (fun same => h same.1.symm)

theorem base_unique (h : Diagram B D) (m : SpinesOf D M) (hi : i ∈ D \ M) :
    ∃! p, Base M i p := by
  obtain ⟨k, hk, same, _⟩ := m.tooth i hi.1
  have dir := tooth_direction m hi hk same
  have a := h.base i hi.1 k (m.sub hk) same dir
  have b := h.base k (m.sub hk) i hi.1 same.symm (Ne.symm dir)
  refine ⟨along i.bar k.bar.level, ⟨along_mem.mpr ⟨a.1.le, a.2.le⟩,
    k, hk, same, ?_⟩, ?_⟩
  · rw [cross_along dir]
    exact along_mem.mpr ⟨b.1.le, b.2.le⟩
  · rintro q ⟨ai, j, hj, lab, aj⟩
    have hjk : j = k := m.labels hj hk (lab.symm.trans same)
    subst j
    obtain ⟨x, _, hx⟩ := on_rod ai
    obtain ⟨y, _, hy⟩ := on_rod aj
    have eq := cross_coordinate dir (hx.trans hy.symm)
    exact hx.symm.trans (congrArg (along i.bar) eq)

theorem base_injective (h : Diagram B D) (m : SpinesOf D M)
    (hi : i ∈ D \ M) (hj : j ∈ D \ M) (a : Base M i p) (b : Base M j p) : i = j := by
  have lab : i.label = j.label := by
    by_contra ne
    exact Set.disjoint_left.mp (h.apart i hi.1 j hj.1 ne) a.1 b.1
  obtain ⟨k, hk, ik, _⟩ := a.2
  have ih := tooth_direction m hi hk ik
  have jh := tooth_direction m hj hk (lab.symm.trans ik)
  have dir : i.bar.vertical = j.bar.vertical := by
    cases hk' : k.bar.vertical <;> cases hi' : i.bar.vertical <;>
      cases hj' : j.bar.vertical <;> simp_all
  exact one_direction (E := ∅) h hi.1 hj.1 (Or.inl a.1) (Or.inl b.1) dir

theorem branch_from_bar {s : Segment} {x : ℝ} {W : Region}
    (hx : x ∈ Set.Ioo s.lo s.hi) (sub : points s ⊆ W) (a : Bool) :
    Branch W (along s x) s.vertical a := by
  cases a
  · refine ⟨x - s.lo, sub_pos.mpr hx.1, fun t ht => sub ?_⟩
    have eq : shift (along s x) s.vertical false t = along s (x - t) := by
      cases hv : s.vertical <;> simp [along, shift, offset, hv]
    rw [eq, along_mem]
    exact ⟨by linarith [ht.2], by linarith [ht.1, hx.2]⟩
  · refine ⟨s.hi - x, sub_pos.mpr hx.2, fun t ht => sub ?_⟩
    have eq : shift (along s x) s.vertical true t = along s (x + t) := by
      cases hv : s.vertical <;> simp [along, shift, offset, hv]
    rw [eq, along_mem]
    exact ⟨by linarith [ht.1, hx.1], by linarith [ht.2]⟩

private theorem rod_branch (h : Diagram B D) (hi : i ∈ D) (hj : j ∈ D)
    (same : i.label = j.label) (dir : i.bar.vertical ≠ j.bar.vertical)
    (a : p ∈ points i.bar) (b : p ∈ points j.bar) (E : Set Stroke) (sgn : Bool) :
    Branch (walls B D E) p i.bar.vertical sgn := by
  obtain ⟨x, _, hx⟩ := on_rod a
  obtain ⟨y, _, hy⟩ := on_rod b
  have eq := cross_coordinate dir (hx.trans hy.symm)
  rw [← hx, eq]
  exact branch_from_bar (h.base i hi j hj same dir)
    (fun _ hp => Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, hp⟩))) sgn

theorem base_sector (h : Diagram B D) (m : SpinesOf D M)
    (hi : i ∈ D \ M) (a : Base M i p) (E : Set Stroke) (d : Dir) :
    Sector (walls B D E) p d := by
  obtain ⟨pi, k, hk, same, pk⟩ := a
  have dir := tooth_direction m hi hk same
  have iB := rod_branch h hi.1 (m.sub hk) same dir pi pk E
  have kB := rod_branch h (m.sub hk) hi.1 same.symm (Ne.symm dir) pk pi E
  cases hv : i.bar.vertical
  · have hw : k.bar.vertical = true := by cases hw : k.bar.vertical <;> simp_all
    exact ⟨hv ▸ iB d.1, hw ▸ kB d.2⟩
  · have hw : k.bar.vertical = false := by cases hw : k.bar.vertical <;> simp_all
    exact ⟨hw ▸ kB d.1, hv ▸ iB d.2⟩

theorem base_carriers (_h : Diagram B D) (m : SpinesOf D M)
    (hi : i ∈ D \ M) (a : Base M i p) (E : Set Stroke) :
    Carrier B D E p false (some i.label) ∧ Carrier B D E p true (some i.label) := by
  obtain ⟨pi, k, hk, same, pk⟩ := a
  have dir := tooth_direction m hi hk same
  cases hv : i.bar.vertical
  · have hw : k.bar.vertical = true := by cases hw : k.bar.vertical <;> simp_all
    exact ⟨⟨i, hi.1, hv, rfl, Or.inl pi⟩, ⟨k, m.sub hk, hw, same.symm, Or.inl pk⟩⟩
  · have hw : k.bar.vertical = false := by cases hw : k.bar.vertical <;> simp_all
    exact ⟨⟨k, m.sub hk, hw, same.symm, Or.inl pk⟩, ⟨i, hi.1, hv, rfl, Or.inl pi⟩⟩

end Lax610153Proofs
