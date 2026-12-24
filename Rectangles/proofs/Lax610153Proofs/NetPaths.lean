import Lax610153.PlaneNet

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.CellGrid Lax610153.PlaneNet

private abbrev gridLink (f g : ℤ → ℝ) (p q : Site) : Region :=
  Set.uIcc (node f g p) (node f g q)

private theorem grid_east_link {f g : ℤ → ℝ} (hf : StrictMono f) (p : Site) :
    gridLink f g p (east p) = Set.Icc (f p.1) (f (p.1+1)) ×ˢ {g p.2} := by
  rw [gridLink, Set.uIcc_prod_eq]
  change Set.uIcc (f p.1) (f (p.1+1)) ×ˢ Set.uIcc (g p.2) (g p.2) = _
  rw [Set.uIcc_of_le (hf (by omega)).le, Set.uIcc_self]

private theorem grid_north_link {f g : ℤ → ℝ} (hg : StrictMono g) (p : Site) :
    gridLink f g p (north p) = {f p.1} ×ˢ Set.Icc (g p.2) (g (p.2+1)) := by
  rw [gridLink, Set.uIcc_prod_eq]
  change Set.uIcc (f p.1) (f p.1) ×ˢ Set.uIcc (g p.2) (g (p.2+1)) = _
  rw [Set.uIcc_of_le (hg (by omega)).le, Set.uIcc_self]

private theorem index_end {f : ℤ → ℝ} (hf : StrictMono f) {i j : ℤ}
    (h : f j ∈ Set.Icc (f i) (f (i+1))) : j = i ∨ j = i+1 := by
  have lo := hf.le_iff_le.mp h.1
  have hi := hf.le_iff_le.mp h.2
  omega

private theorem unit_meet {f : ℤ → ℝ} (hf : StrictMono f) {i j : ℤ} {x : ℝ}
    (ne : i ≠ j) (hi : x ∈ Set.Icc (f i) (f (i+1)))
    (hj : x ∈ Set.Icc (f j) (f (j+1))) :
    ∃ k, (k = i ∨ k = i+1) ∧ (k = j ∨ k = j+1) ∧ x = f k := by
  have ordered {l r : ℤ} (lr : l < r) (hl : x ∈ Set.Icc (f l) (f (l+1)))
      (hr : x ∈ Set.Icc (f r) (f (r+1))) : l+1 = r ∧ x = f r := by
    have le1 : f (l+1) ≤ f r := hf.monotone (by omega)
    have eq : x = f r := le_antisymm (hl.2.trans le1) hr.1
    exact ⟨hf.injective (le_antisymm le1 (eq ▸ hl.2)), eq⟩
  rcases lt_or_gt_of_ne ne with ij | ji
  · obtain ⟨eq, coord⟩ := ordered ij hi hj
    exact ⟨j, Or.inr eq.symm, Or.inl rfl, coord⟩
  · obtain ⟨eq, coord⟩ := ordered ji hj hi
    exact ⟨i, Or.inl rfl, Or.inr eq.symm, coord⟩

private def forward (p : Site) (v : Bool) : Site := if v then north p else east p

private theorem canonical_link (f g : ℤ → ℝ) {p q : Site} (adj : neighbor p q) :
    ∃ a d, ({p,q} : Set Site) = {a, forward a d} ∧
      gridLink f g p q = gridLink f g a (forward a d) := by
  rcases adj with rfl | rfl | back | back
  · exact ⟨p, false, rfl, rfl⟩
  · exact ⟨p, true, rfl, rfl⟩
  · subst p
    exact ⟨q, false, Set.pair_comm _ _, Set.uIcc_comm _ _⟩
  · subst p
    exact ⟨q, true, Set.pair_comm _ _, Set.uIcc_comm _ _⟩

private theorem horizontal_vertical {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {a b : Site} {z : Point} (ha : z ∈ gridLink f g a (east a))
    (hb : z ∈ gridLink f g b (north b)) :
    ∃ w ∈ ({a,east a} : Set Site), w ∈ ({b,north b} : Set Site) ∧ z = node f g w := by
  rw [grid_east_link hf] at ha
  rw [grid_north_link hg] at hb
  have hx := Set.mem_singleton_iff.mp hb.1
  have hy := Set.mem_singleton_iff.mp ha.2
  have x := index_end hf (hx ▸ ha.1 : f b.1 ∈ Set.Icc (f a.1) (f (a.1+1)))
  have y := index_end hg (hy ▸ hb.2 : g a.2 ∈ Set.Icc (g b.2) (g (b.2+1)))
  refine ⟨(b.1,a.2), ?_, ?_, Prod.ext hx hy⟩
  · rcases x with same | next
    · exact Or.inl (Prod.ext same rfl)
    · exact Or.inr (Prod.ext next rfl)
  · rcases y with same | next
    · exact Or.inl (Prod.ext rfl same)
    · exact Or.inr (Prod.ext rfl next)

private theorem canonical_meet {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {a b : Site} {v w : Bool} {z : Point}
    (ha : z ∈ gridLink f g a (forward a v)) (hb : z ∈ gridLink f g b (forward b w)) :
    ({a,forward a v} : Set Site) = {b,forward b w} ∨
      ∃ u ∈ ({a,forward a v} : Set Site),
        u ∈ ({b,forward b w} : Set Site) ∧ z = node f g u := by
  cases v <;> cases w
  · change z ∈ gridLink f g a (east a) at ha
    change z ∈ gridLink f g b (east b) at hb
    rw [grid_east_link hf] at ha hb
    have za := Set.mem_singleton_iff.mp ha.2
    have zb := Set.mem_singleton_iff.mp hb.2
    have y : a.2 = b.2 := hg.injective (za.symm.trans zb)
    by_cases x : a.1 = b.1
    · left
      rw [show a = b from Prod.ext x y]
    · obtain ⟨k, ka, kb, zk⟩ := unit_meet hf x ha.1 hb.1
      right
      refine ⟨(k,a.2), ?_, ?_, Prod.ext zk za⟩
      · rcases ka with same | next
        · exact Or.inl (Prod.ext same rfl)
        · exact Or.inr (Prod.ext next rfl)
      · rcases kb with same | next
        · exact Or.inl (Prod.ext same y)
        · exact Or.inr (Prod.ext next y)
  · exact Or.inr (horizontal_vertical hf hg ha hb)
  · obtain ⟨u, ub, ua, atU⟩ := horizontal_vertical hf hg hb ha
    exact Or.inr ⟨u, ua, ub, atU⟩
  · change z ∈ gridLink f g a (north a) at ha
    change z ∈ gridLink f g b (north b) at hb
    rw [grid_north_link hg] at ha hb
    have za := Set.mem_singleton_iff.mp ha.1
    have zb := Set.mem_singleton_iff.mp hb.1
    have x : a.1 = b.1 := hf.injective (za.symm.trans zb)
    by_cases y : a.2 = b.2
    · left
      rw [show a = b from Prod.ext x y]
    · obtain ⟨k, ka, kb, zk⟩ := unit_meet hg y ha.2 hb.2
      right
      refine ⟨(a.1,k), ?_, ?_, Prod.ext za zk⟩
      · rcases ka with same | next
        · exact Or.inl (Prod.ext rfl same)
        · exact Or.inr (Prod.ext rfl next)
      · rcases kb with same | next
        · exact Or.inl (Prod.ext x same)
        · exact Or.inr (Prod.ext x next)

private theorem grid_links_meet {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p q r s : Site} {z : Point} (first : neighbor p q) (second : neighbor r s)
    (hp : z ∈ gridLink f g p q) (hr : z ∈ gridLink f g r s) :
    ({p,q} : Set Site) = {r,s} ∨
      ∃ u ∈ ({p,q} : Set Site), u ∈ ({r,s} : Set Site) ∧ z = node f g u := by
  obtain ⟨a, v, endpointsA, linkA⟩ := canonical_link f g first
  obtain ⟨b, w, endpointsB, linkB⟩ := canonical_link f g second
  rw [endpointsA, endpointsB]
  exact canonical_meet hf hg (linkA ▸ hp) (linkB ▸ hr)

private theorem finite_sublines {H R : Net} (f g : ℤ → ℝ) (draw : Drawing H)
    (sub : ∀ ⦃x y⦄, R x y → H x y) : IsClosed (lines f g R) := by
  classical
  let V := draw.fin.toFinset
  let E := (V ×ˢ V).filter fun (e : Site × Site) => R e.1 e.2
  have eq : lines f g R = ⋃ e ∈ E, gridLink f g e.1 e.2 := by
    ext z
    constructor
    · rintro ⟨p, q, edge, hz⟩
      have inP : p ∈ V := draw.fin.mem_toFinset.mpr ⟨q, sub edge⟩
      have inQ : q ∈ V := draw.fin.mem_toFinset.mpr ⟨p, draw.sym (sub edge)⟩
      exact Set.mem_iUnion₂.mpr ⟨(p,q),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨inP,inQ⟩,edge⟩, hz⟩
    · intro hz
      obtain ⟨⟨p,q⟩, he, hz⟩ := Set.mem_iUnion₂.mp hz
      exact ⟨p,q,(Finset.mem_filter.mp he).2,hz⟩
  rw [eq]
  apply isClosed_biUnion_finset
  intro e _
  rw [gridLink, Set.uIcc_prod_eq]
  exact isClosed_Icc.prod isClosed_Icc

private theorem grid_neighbor_ne {p q : Site} (h : neighbor p q) : p ≠ q := by
  rintro rfl
  rcases h with h | h | h | h
  · have eq := congrArg Prod.fst h
    change p.1 + 1 = p.1 at eq
    omega
  · have eq := congrArg Prod.snd h
    change p.2 + 1 = p.2 at eq
    omega
  · have eq := congrArg Prod.fst h
    change p.1 + 1 = p.1 at eq
    omega
  · have eq := congrArg Prod.snd h
    change p.2 + 1 = p.2 at eq
    omega

private theorem node_inj {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    Function.Injective (node f g) :=
  fun _ _ h => Prod.ext (hf.injective (congrArg Prod.fst h)) (hg.injective (congrArg Prod.snd h))

private theorem connected_away {H : Net} {f g : ℤ → ℝ} (hf : StrictMono f)
    (hg : StrictMono g) (draw : Drawing H) (B : Set Site)
    (single : ∀ ⦃u v⦄, u ∈ B → v ∈ B → u = v)
    (conn : IsPreconnected (lines f g H \ (node f g '' B)))
    {p q : Site} (hp : p ∈ support H) (hq : q ∈ support H) (np : p ∉ B) (nq : q ∉ B) :
    Relation.ReflTransGen (fun u v => H u v ∧ u ∉ B ∧ v ∉ B) p q := by
  classical
  let G : Net := fun u v => H u v ∧ u ∉ B ∧ v ∉ B
  let reach := Relation.ReflTransGen G p
  let side (test : Site → Prop) : Net := fun u v =>
    H u v ∧ ∃ a ∈ ({u,v} : Set Site), a ∉ B ∧ test a
  change reach q
  by_contra notReach
  have same {x y u v : Site} (edge : H x y)
      (hu : u ∈ ({x,y} : Set Site)) (hv : v ∈ ({x,y} : Set Site))
      (nu : u ∉ B) (nv : v ∉ B) : reach u ↔ reach v := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact ⟨fun h => h.tail ⟨edge,nu,nv⟩, fun h => h.tail ⟨draw.sym edge,nv,nu⟩⟩
    · exact ⟨fun h => h.tail ⟨draw.sym edge,nu,nv⟩, fun h => h.tail ⟨edge,nv,nu⟩⟩
    · rfl
  have cover : lines f g H \ (node f g '' B) ⊆
      lines f g (side reach) ∪ lines f g (side fun a => ¬ reach a) := by
    rintro z ⟨⟨x,y,edge,onLink⟩,_⟩
    have good : ∃ a ∈ ({x,y} : Set Site), a ∉ B := by
      by_cases nx : x ∈ B
      · exact ⟨y, Or.inr rfl, fun ny => grid_neighbor_ne (draw.unit edge) (single nx ny)⟩
      · exact ⟨x, Or.inl rfl, nx⟩
    obtain ⟨a, ha, na⟩ := good
    by_cases ca : reach a
    · exact Or.inl ⟨x,y,⟨edge,a,ha,na,ca⟩,onLink⟩
    · exact Or.inr ⟨x,y,⟨edge,a,ha,na,ca⟩,onLink⟩
  have endpoint {x : Site} (hx : x ∈ support H) (nx : x ∉ B)
      (test : Site → Prop) (yes : test x) :
      node f g x ∈ (lines f g H \ (node f g '' B)) ∩ lines f g (side test) := by
    obtain ⟨y, edge⟩ := hx
    refine ⟨⟨⟨x,y,edge,Set.left_mem_uIcc⟩, ?_⟩,
      ⟨x,y,⟨edge,x,Or.inl rfl,nx,yes⟩,Set.left_mem_uIcc⟩⟩
    rintro ⟨v,hv,eq⟩
    exact nx (node_inj hf hg eq ▸ hv)
  obtain ⟨z, hz, left, right⟩ := isPreconnected_closed_iff.mp conn _ _
    (finite_sublines f g draw (fun {_ _} h => h.1)) (finite_sublines f g draw (fun {_ _} h => h.1)) cover
    ⟨_, endpoint hp np reach Relation.ReflTransGen.refl⟩
    ⟨_, endpoint hq nq (fun a => ¬ reach a) notReach⟩
  obtain ⟨x, y, ⟨first, a, ha, na, ra⟩, onFirst⟩ := left
  obtain ⟨u, v, ⟨second, b, hb, nb, rb⟩, onSecond⟩ := right
  rcases grid_links_meet hf hg (draw.unit first) (draw.unit second) onFirst onSecond with eq | meet
  · exact rb ((same first ha (eq.symm ▸ hb) na nb).mp ra)
  · obtain ⟨k, hk, hk', eq⟩ := meet
    have nk : k ∉ B := fun mem => hz.2 ⟨k,mem,eq.symm⟩
    exact rb ((same second hk' hb nk nb).mp ((same first ha hk na nk).mp ra))

/-- A preconnected finite drawing induces a connected graph on the grid sites. -/
theorem lines_connected {H : Net} {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (draw : Drawing H) (conn : IsPreconnected (lines f g H)) : connected H := by
  intro p hp q hq
  have away : IsPreconnected (lines f g H \ (node f g '' (∅ : Set Site))) := by
    simpa using conn
  have path := connected_away hf hg draw (∅ : Set Site) (fun {_ _} h _ => h.elim) away
    hp hq (Set.notMem_empty _) (Set.notMem_empty _)
  exact Relation.ReflTransGen.mono (fun _ _ h => h.1) p q path

/-- Preconnectedness after removing each drawn vertex gives paths that avoid
that vertex in the graph. -/
theorem lines_robust {H : Net} {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (draw : Drawing H)
    (conn : ∀ v ∈ support H, IsPreconnected (lines f g H \ {node f g v}))
    (net : connected H) : robust H := by
  intro v p hp q hq np nq
  by_cases present : v ∈ support H
  · have away : IsPreconnected (lines f g H \ (node f g '' ({v} : Set Site))) := by
      simpa using conn v present
    have singleton (a b : Site) (ha : a ∈ ({v} : Set Site)) (hb : b ∈ ({v} : Set Site)) :
        a = b := (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
    exact connected_away hf hg draw {v} (fun {_ _} => singleton _ _) away hp hq np nq
  · refine Relation.ReflTransGen.mono ?_ p q (net p hp q hq)
    intro a b h
    exact ⟨h, (fun eq => present ⟨b,eq ▸ h⟩), (fun eq => present ⟨a,eq ▸ draw.sym h⟩)⟩

end Lax610153Proofs
