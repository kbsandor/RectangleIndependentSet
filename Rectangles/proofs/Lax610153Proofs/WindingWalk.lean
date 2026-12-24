import Lax610153Proofs.WindingNetwork
import Lax610153Proofs.GuideCell
import Lax610153Proofs.MarkedApproach
import Lax610153Proofs.ExtractWalk
import Lax610153Proofs.BoundaryDegree
import Lax610153.Winding

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridIndex Lax610153.IndexTree Lax610153.GridNetwork
open Lax610153.Spines Lax610153.SegmentTrees Lax610153.Shells Lax610153.Winding
open Lax610153.DiskCuts Lax610153.LinkChains Lax610153.Guides

variable {n : ℕ} {R : Fin n → Box ℕ} {V X : Family n} {F P : Region}
  {Q : Fin n → Box ℝ} {S : Fin n → Segment} {T : Family n} {k : ℕ}

theorem circulation_rim (W : Finset Site) (a b : Site → Color)
    (agree : ∀ x y, edge W x y → a x = b x ∧ a y = b y) :
    circulation W a = circulation W b := by
  unfold circulation
  apply flux_congr W (fun p => jump (a p) (a (east p))) (fun p => jump (a p) (a (north p)))
    (fun p => jump (b p) (b (east p))) (fun p => jump (b p) (b (north p))) (fun _ => 0)
  · intro p hp
    obtain ⟨eq,eq'⟩ := agree p (east p) (Or.inl ⟨hp,rfl⟩)
    simp only [eq,eq',sub_self]
  · intro p hp
    obtain ⟨eq,eq'⟩ := agree p (north p) (Or.inr (Or.inr (Or.inl ⟨hp,rfl⟩)))
    simp only [eq,eq',sub_self]

theorem guided_middle (h : ShellFamily R V F Q) (reg : IsRegion P) (sub : X ⊆ V)
    (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P) {f g : ℤ → ℝ} {U : Region → Finset Site}
    (hf : StrictMono f) (hg : StrictMono g) (domain : mosaic f g (U P) = P)
    (boxes : ∀ i ∈ V, ∃ A, mosaic f g A = boxSet (Q i))
    {L : Set Region} (tree : GridTree f g U k F L) (leaf : Fin n → Region)
    (inj : Set.InjOn leaf (T : Set (Fin n)))
    (iso : ∀ i ∈ T, leaf i ∈ L ∧ points (S i) ⊆ interior (leaf i))
    (inside : P ⊆ F) (col : Point → Color) (short : shortRoutes P X Q col)
    (degree : circulation (U P) (col ∘ node f g) ≠ 0) :
    ∃ p ∈ frontier P, ∃ q ∈ frontier P, ¬near (col p) (col q) ∧ middle P V X Q S T k p q := by
  obtain ⟨y,guide,approach⟩ := marked_guide_exists h reg sub fit
  let fixed := fun x => node f g x ∈ marked P V Q
  let label := fun x => col (y (node f g x))
  have little {p x z : Site} (hp : p ∈ U P) (hx : node f g x ∈ boxSet (square f g p))
      (hz : node f g z ∈ boxSet (square f g p)) (a : fixed x) (b : fixed z) :
      near (label x) (label z) := by
    have cell : boxSet (square f g p) ⊆ P := by
      rw [← domain]
      exact fun _ hit => Set.mem_iUnion₂.mpr ⟨p,hp,hit⟩
    exact guide_cell h reg sub fit guide short hf hg (fun i hi => boxes i (sub hi))
      cell ⟨hx,a⟩ ⟨hz,b⟩
  have flat : cellClose (U P) fixed label := by
    intro p hp a _ b _
    have h₁ := (hf (show p.1 < p.1+1 by omega)).le
    have h₂ := (hg (show p.2 < p.2+1 by omega)).le
    exact Or.inl (little hp ⟨⟨le_rfl,h₁⟩,le_rfl,h₂⟩ ⟨⟨h₁,le_rfl⟩,h₂,le_rfl⟩ a b)
  have direct {A : Finset Site} (subA : A ⊆ U P) {x z : Site}
      (e : edge A x z) (a : fixed x) (b : fixed z) : near (label x) (label z) := by
    obtain ⟨_,p,hp,span⟩ := occupied_edge hf hg subA e
    exact little hp (span Set.left_mem_uIcc) (span Set.right_mem_uIcc) a b
  have rim (x z : Site) (e : edge (U P) x z) :
      node f g x ∈ frontier P ∧ node f g z ∈ frontier P := by
    rw [← domain]
    have span := edge_frontier hf hg e
    exact ⟨span Set.left_mem_uIcc,span Set.right_mem_uIcc⟩
  have markedRim (x z : Site) (e : edge (U P) x z) : fixed x ∧ fixed z :=
    ⟨Or.inl (rim x z e).1,Or.inl (rim x z e).2⟩
  have index : circulation (U P) label ≠ 0 := by
    rw [circulation_rim _ label (col ∘ node f g) (fun x z e =>
      ⟨congrArg col (guide.onBoundary _ (rim x z e).1),
       congrArg col (guide.onBoundary _ (rim x z e).2)⟩)]
    exact degree
  have contain : U P ⊆ U F := by
    rw [← mosaic_subset_iff hf hg,domain,(grid_root tree).2.2]
    exact inside
  obtain ⟨G,net,fail⟩ := winding_network hf hg tree leaf inj iso contain flat markedRim
    (fun x z e => direct (Finset.Subset.refl _) e (markedRim x z e).1 (markedRim x z e).2) index
  unfold allShort at fail
  push Not at fail
  obtain ⟨a,b,join,far⟩ := fail
  have ne : a ≠ b := fun eq => far (Or.inl (congrArg label eq))
  rcases join with ⟨fa,fb,e⟩ | connect
  · obtain ⟨A,sA,eA⟩ := net.cells a b e
    exact (far (direct sA eA fa fb)).elim
  obtain ⟨m,le,x,first,last,walk,hp,hq⟩ := extract_walk h reg sub fit hf hg domain boxes net connect ne
  have sep : ¬ near (col (y (x 0))) (col (y (x m))) := by rw [first,last]; exact far
  have p := guide.target _ ⟨hp.1.1,hp.2⟩
  have q := guide.target _ ⟨hq.1.1,hq.2⟩
  exact ⟨_,p,_,q,sep,m,le,x,walk,fun eq => sep (Or.inl (congrArg (col ∘ y) eq)),
    hp,hq,reaches_symm (approach _ hp),reaches_symm (approach _ hq),
    fun r => sep (short _ p _ q r)⟩

/-- Finite winding argument for lines 1073–1155. Both alternatives
separate a positive fraction of the old corners on each open arc.
No annulus, choice of a common subdivision or path is an input. -/
theorem winding_walk (h : ShellFamily R V F Q) (disk : IsDisk P)
    (inside : P ⊆ F) (large : 32 ≤ sides P) (sub : X ⊆ V)
    (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P) (isolated : isolates S T F k) :
    ∃ p q, balanced P p q ∧ (reaches (freePart P X Q) 10 p q ∨ middle P V X Q S T k p q) := by
  obtain ⟨reg,γ,cont,ends,ginj,image⟩ := disk
  obtain ⟨L,leaf,tr,inj,iso⟩ := isolated
  let N := insert P (V.image fun i => boxSet (Q i))
  have good (K : Region) (mem : K ∈ N) : IsRegion K := by
    rcases Finset.mem_insert.mp mem with rfl | hit
    · exact reg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hit
    exact ⟨1,fun _ => Q i,fun _ => h.size i,by ext z; simp⟩
  obtain ⟨f,g,U,hf,hg,grid,tree⟩ := tree_grid tr N good
  have domain := grid P (Finset.mem_insert_self _ _)
  have boxes : ∀ i ∈ V, ∃ A, mosaic f g A = boxSet (Q i) :=
    fun i hi => ⟨_,grid _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))⟩
  have result := boundary_degree hf hg (U P) cont ends ginj (by rwa [domain]) (by rwa [domain])
  rw [domain] at result
  obtain ⟨t,D,col,loc,times,apart,degree⟩ := result
  have spaced (p : Point) (hp : p ∈ frontier P) (q : Point) (hq : q ∈ frontier P)
      (diff : ¬near (col p) (col q)) : balanced P p q :=
    ⟨hp,hq,fun eq => diff (Or.inl (congrArg col eq)),γ,t,D,cont,ends,ginj,image,loc,times,
      apart p q diff⟩
  by_cases short : shortRoutes P X Q col
  · obtain ⟨p,hp,q,hq,diff,mid⟩ :=
      guided_middle h reg sub fit hf hg domain boxes tree leaf inj iso inside col short degree
    exact ⟨p,q,spaced p hp q hq diff,Or.inr mid⟩
  unfold shortRoutes at short
  push Not at short
  obtain ⟨p,hp,q,hq,path,diff⟩ := short
  exact ⟨p,q,spaced p hp q hq diff,Or.inl path⟩

end Lax610153Proofs
