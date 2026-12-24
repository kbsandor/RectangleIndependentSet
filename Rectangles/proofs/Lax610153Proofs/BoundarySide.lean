import Lax610153Proofs.BoundaryNet
import Lax610153Proofs.NetCells

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.PlaneNet
open scoped Classical

private theorem axis_core_no_node {f : ℤ → ℝ} (hf : StrictMono f) {i j : ℤ} {u : ℝ}
    (h : u ∈ Set.Ioo (f i) (f (i+1))) : u ≠ f j := by
  rintro rfl
  have lo := hf.lt_iff_lt.mp h.1
  have hi := hf.lt_iff_lt.mp h.2
  omega

private def openCore (f g : ℤ → ℝ) (x y : Site) : Prop :=
  ∃ S : Region, S.Nonempty ∧ IsPreconnected S ∧
    closure S = Set.uIcc (node f g x) (node f g y) ∧
    ∀ z ∈ S, ∀ v : Site, z ≠ node f g v

private theorem core_swap {f g : ℤ → ℝ} {x y : Site} (h : openCore f g x y) :
    openCore f g y x := by
  obtain ⟨S,ne,c,eq,out⟩ := h
  exact ⟨S,ne,c,eq.trans (Set.uIcc_comm _ _),out⟩

private theorem edge_core {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {x y : Site} (e : edge W x y) : openCore f g x y := by
  have eastCore (p : Site) : openCore f g p (east p) := by
    have lt : f p.1 < f (p.1+1) := hf (by omega)
    refine ⟨Set.Ioo (f p.1) (f (p.1+1)) ×ˢ {g p.2},
      (Set.nonempty_Ioo.mpr lt).prod (Set.singleton_nonempty _),
      isPreconnected_Ioo.prod isPreconnected_singleton,?_ ,?_⟩
    · rw [horizontal_edge_eq hf,closure_prod_eq,closure_Ioo lt.ne,isClosed_singleton.closure_eq]
    · intro z hz v eq
      exact axis_core_no_node hf hz.1 (congrArg Prod.fst eq)
  have northCore (p : Site) : openCore f g p (north p) := by
    have lt : g p.2 < g (p.2+1) := hg (by omega)
    refine ⟨({f p.1} : Set ℝ) ×ˢ Set.Ioo (g p.2) (g (p.2+1)),
      (Set.singleton_nonempty _).prod (Set.nonempty_Ioo.mpr lt),
      isPreconnected_singleton.prod isPreconnected_Ioo,?_ ,?_⟩
    · rw [vertical_edge_eq hg,closure_prod_eq,closure_Ioo lt.ne,isClosed_singleton.closure_eq]
    · intro z hz v eq
      exact axis_core_no_node hg hz.2 (congrArg Prod.snd eq)
  rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact eastCore x
  · exact core_swap (eastCore y)
  · exact northCore x
  · exact core_swap (northCore y)

private theorem edge_side {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {p q x y : Site} {A B : Region} (cl : IsClosed A) (cr : IsClosed B)
    (cover : A ∪ B = frontier (mosaic f g W))
    (joint : A ∩ B = {node f g p,node f g q}) (e : edge W x y) :
    let I := Set.uIcc (node f g x) (node f g y)
    (I ⊆ A ∨ I ⊆ B) ∧ ¬ (I ⊆ A ∧ I ⊆ B) := by
  obtain ⟨S,ne,conn,eq,out⟩ := edge_core hf hg e
  let I := Set.uIcc (node f g x) (node f g y)
  have sub : S ⊆ I := by
    dsimp [I]
    rw [← eq]
    exact subset_closure
  have into : S ⊆ A ∪ B := fun _ hz => cover.symm ▸ edge_frontier hf hg e (sub hz)
  have only (z : Point) (hz : z ∈ S) (ha : z ∈ A) (hb : z ∈ B) : False := by
    have ends : z ∈ ({node f g p,node f g q} : Set Point) := joint ▸ ⟨ha,hb⟩
    rcases Set.mem_insert_iff.mp ends with he | he
    · exact out z hz p he
    · exact out z hz q (Set.mem_singleton_iff.mp he)
  refine ⟨?_,?_⟩
  · by_cases sa : S ⊆ A
    · exact Or.inl (eq ▸ closure_minimal sa cl)
    · by_cases sb : S ⊆ B
      · exact Or.inr (eq ▸ closure_minimal sb cr)
      · obtain ⟨u,hu,outA⟩ := Set.not_subset.mp sa
        obtain ⟨v,hv,outB⟩ := Set.not_subset.mp sb
        obtain ⟨z,hz,ha,hb⟩ := isPreconnected_closed_iff.mp conn A B cl cr into
          ⟨v,hv,(into hv).resolve_right outB⟩ ⟨u,hu,(into hu).resolve_left outA⟩
        exact (only z hz ha hb).elim
  · rintro ⟨la,lb⟩
    obtain ⟨z,hz⟩ := ne
    exact only z hz (la (sub hz)) (lb (sub hz))

private theorem subdrawing (f g : ℤ → ℝ) (W : Finset Site) (A : Region) :
    Drawing (fun x y => edge W x y ∧ Set.uIcc (node f g x) (node f g y) ⊆ A) := by
  refine ⟨fun e => ⟨grid_edge_symm e.1,by rw [Set.uIcc_comm]; exact e.2⟩,
    fun e => grid_edge_unit e.1,?_⟩
  exact (grid_net W).fin.subset fun x ⟨y,e,_⟩ => ⟨y,e⟩

private theorem drawing_lines_closed {f g : ℤ → ℝ} {H : Net} (h : Drawing H) :
    IsClosed (lines f g H) := by
  let E : Set (Site × Site) := {e | H e.1 e.2}
  have finite : E.Finite := (h.fin.prod h.fin).subset fun e he =>
    ⟨⟨e.2,he⟩,⟨e.1,h.sym he⟩⟩
  have eq : lines f g H = ⋃ e ∈ E, Set.uIcc (node f g e.1) (node f g e.2) := by
    ext z
    constructor
    · rintro ⟨p,q,e,hz⟩
      exact Set.mem_iUnion₂.mpr ⟨(p,q),e,hz⟩
    · intro hz
      obtain ⟨⟨p,q⟩,e,near⟩ := Set.mem_iUnion₂.mp hz
      exact ⟨p,q,e,near⟩
  rw [eq]
  exact finite.isClosed_biUnion fun _ _ => by
    rw [Set.uIcc_prod_eq]
    exact isClosed_Icc.prod isClosed_Icc

private theorem side_has_edge {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {H : Net} (draw : Drawing H) (under : ∀ x y, H x y → edge W x y)
    {C : Region} {p q : Site} (conn : IsPreconnected C)
    (cover : C ⊆ lines f g H ∪ ({node f g p,node f g q} : Set Point))
    (hp : node f g p ∈ C) (hq : node f g q ∈ C) (ne : p ≠ q) :
    ∃ y, H p y := by
  have diff : node f g p ≠ node f g q := fun eq =>
    ne (Prod.ext (hf.injective (congrArg Prod.fst eq)) (hg.injective (congrArg Prod.snd eq)))
  let L := lines f g H ∪ ({node f g q} : Set Point)
  have split : C ⊆ {node f g p} ∪ L := by
    intro z hz
    rcases cover hz with cut | endp
    · exact Or.inr (Or.inl cut)
    · rcases Set.mem_insert_iff.mp endp with left | right
      · exact Or.inl (Set.mem_singleton_iff.mpr left)
      · exact Or.inr (Or.inr right)
  have closed : IsClosed L := (drawing_lines_closed draw).union isClosed_singleton
  obtain ⟨z,_,eq,whereAt⟩ := isPreconnected_closed_iff.mp conn {node f g p} L
    isClosed_singleton closed split ⟨_,hp,rfl⟩ ⟨_,hq,Or.inr rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp eq
  have pLine : node f g p ∈ lines f g H :=
    whereAt.resolve_right fun eq => diff (Set.mem_singleton_iff.mp eq)
  obtain ⟨a,b,ab,on⟩ := pLine
  rcases edge_only_nodes hf hg (under a b ab) on with rfl | rfl
  · exact ⟨b,ab⟩
  · exact ⟨a,draw.sym ab⟩

private theorem one_odd {H : Net} {p x : Site} (draw : Drawing H)
    (only : ∀ y, H p y ↔ y = x) : ¬ evenAt H p := by
  have adj := draw.unit ((only x).mpr rfl)
  rcases grid_neighbor_iff.mp adj with rfl | rfl | rfl | rfl <;>
    simp [evenAt,only,east,west,north,south,Prod.ext_iff] <;> omega

/-- Splitting the disk frontier into two closed arcs colors each
boundary edge by its arc. Only their two common endpoints have odd
degree in the first arc's edge network. -/
theorem boundary_side {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {p q : Site} {A B : Region} (disk : IsDisk (mosaic f g W))
    (ne : p ≠ q) (cl : IsClosed A) (cr : IsClosed B)
    (union : A ∪ B = frontier (mosaic f g W))
    (joint : A ∩ B = {node f g p,node f g q}) (ac : IsPreconnected A) (bc : IsPreconnected B) :
    ∃ H : Net, Drawing H ∧ (∀ x y, H x y → edge W x y) ∧
      (∀ x y, H x y → Set.uIcc (node f g x) (node f g y) ⊆ A) ∧
      (∀ x y, edge W x y → ¬H x y → Set.uIcc (node f g x) (node f g y) ⊆ B) ∧
      (∀ v, evenAt H v ↔ v ≠ p ∧ v ≠ q) := by
  let H : Net := fun x y => edge W x y ∧ Set.uIcc (node f g x) (node f g y) ⊆ A
  let J : Net := fun x y => edge W x y ∧ Set.uIcc (node f g x) (node f g y) ⊆ B
  have dH : Drawing H := subdrawing f g W A
  have dJ : Drawing J := subdrawing f g W B
  have assign {x y : Site} (e : edge W x y) := edge_side hf hg cl cr union joint e
  have view (z : Point) (hz : z ∈ A ∪ B) : z ∈ lines f g (edge W) :=
    (boundary_lines hf hg W).symm ▸ union ▸ hz
  have coverA : A ⊆ lines f g H ∪ ({node f g p,node f g q} : Set Point) := by
    intro z hz
    obtain ⟨x,y,e,on⟩ := view z (Or.inl hz)
    rcases (assign e).1 with left | right
    · exact Or.inl ⟨x,y,⟨e,left⟩,on⟩
    · exact Or.inr (joint ▸ ⟨hz,right on⟩)
  have coverB : B ⊆ lines f g J ∪ ({node f g p,node f g q} : Set Point) := by
    intro z hz
    obtain ⟨x,y,e,on⟩ := view z (Or.inr hz)
    rcases (assign e).1 with left | right
    · exact Or.inr (joint ▸ ⟨left on,hz⟩)
    · exact Or.inl ⟨x,y,⟨e,right⟩,on⟩
  have onP : node f g p ∈ A ∩ B := joint.symm ▸ Set.mem_insert _ _
  have onQ : node f g q ∈ A ∩ B := joint.symm ▸ Set.mem_insert_of_mem _ rfl
  have endpointOdd {v w : Site} (diff : v ≠ w)
      (pair : ({node f g p,node f g q} : Set Point) = {node f g v,node f g w})
      (hv : node f g v ∈ A ∩ B) (hw : node f g w ∈ A ∩ B) : ¬ evenAt H v := by
    obtain ⟨a,ha⟩ := side_has_edge hf hg dH (fun _ _ e => e.1) ac
      (pair ▸ coverA) hv.1 hw.1 diff
    obtain ⟨b,hb⟩ := side_has_edge hf hg dJ (fun _ _ e => e.1) bc
      (pair ▸ coverB) hv.2 hw.2 diff
    have neAB : a ≠ b := fun e => (assign ha.1).2 ⟨ha.2,e.symm ▸ hb.2⟩
    obtain ⟨c,d,_,all⟩ := disk_two hf hg W disk v ⟨a,ha.1⟩
    have only (y : Site) (mem : edge W v y) : y = a ∨ y = b := by
      have bc := (all b).mp hb.1
      rcases (all a).mp ha.1 with rfl | rfl
      · have same := bc.resolve_left neAB.symm
        simpa only [← same] using (all y).mp mem
      · have same := bc.resolve_right neAB.symm
        simpa only [← same,or_comm] using (all y).mp mem
    apply one_odd dH
    intro y
    constructor
    · intro ey
      rcases only y ey.1 with eq | eq
      · exact eq
      · exact ((assign hb.1).2 ⟨eq ▸ ey.2,hb.2⟩).elim
    · rintro rfl
      exact ha
  refine ⟨H,dH,fun _ _ h => h.1,fun _ _ h => h.2,?_,?_⟩
  · intro x y e out
    exact (assign e).1.resolve_left (fun on => out ⟨e,on⟩)
  · intro v
    constructor
    · intro even
      exact ⟨fun e => endpointOdd ne rfl onP onQ (e ▸ even),
        fun e => endpointOdd ne.symm (Set.pair_comm _ _) onQ onP (e ▸ even)⟩
    · rintro ⟨vp,vq⟩
      have nodeNe {x y : Site} (diff : x ≠ y) : node f g x ≠ node f g y := fun eq =>
        diff (Prod.ext (hf.injective (congrArg Prod.fst eq)) (hg.injective (congrArg Prod.snd eq)))
      have outside : node f g v ∉ A ∩ B := by
        rw [joint]
        simp [nodeNe vp,nodeNe vq]
      by_cases inA : node f g v ∈ A
      · have full (y : Site) : H v y ↔ edge W v y := by
          refine ⟨fun h => h.1,fun e => ?_⟩
          rcases (assign e).1 with la | lb
          · exact ⟨e,la⟩
          · exact (outside ⟨inA,lb Set.left_mem_uIcc⟩).elim
        simpa only [evenAt,full] using rim_even W v
      · have none (y : Site) : ¬ H v y := fun e => inA (e.2 Set.left_mem_uIcc)
        simp [evenAt,none]

end Lax610153Proofs
