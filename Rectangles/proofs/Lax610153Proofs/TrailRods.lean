import Lax610153Proofs.TrailCost
import Lax610153Proofs.KeepTeeth

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs
open Lax610153.Extensions Lax610153.Predecessor Lax610153.Versions Lax610153.Levels
open Lax610153.StripFamily Lax610153.MixedCost Lax610153.MixedUpdate
open Lax610153.StripSchedule Lax610153.Required Lax610153.Deletions
open scoped BigOperators Classical

variable {ι α : Type} [DecidableEq ι] [LinearOrder α]
variable {S : ι → Segment} {B : Cell}
variable {g : Rules ι} {m s d total : ℕ} {policy : Policy S B m s α}
variable {h k : Level S B m s} {X Y : Sheet m s} {ds : List ℕ}

private theorem free_difference {a b c : Finset ι} (ab : b ⊆ a) (bc : c ⊆ b) :
    ((a : Set ι) \ (c : Set ι)) =
      ((a : Set ι) \ (b : Set ι)) ∪ ((b : Set ι) \ (c : Set ι)) := by
  ext j
  simp only [Set.mem_sdiff,Set.mem_union,Finset.mem_coe]
  constructor
  · intro hj
    by_cases hb : j ∈ b
    · exact Or.inr ⟨hb,hj.2⟩
    · exact Or.inl ⟨hj.1,hb⟩
  · rintro (⟨ha,hn⟩ | ⟨hb,hn⟩)
    · exact ⟨ha,fun hc => hn (bc hc)⟩
    · exact ⟨ab hb,hn⟩

/-- The final assigned bars are exactly the old assigned bars together
with the input segments consumed along the trail. -/
theorem trail_assigned (tr : Trail g policy h X ds k Y total) :
    k.q.free ⊆ h.q.free ∧
      Rod.bar '' (k.A.D \ k.A.M) =
        Rod.bar '' (h.A.D \ h.A.M) ∪ S '' ((h.q.free : Set ι) \ (k.q.free : Set ι)) := by
  induction tr with
  | nil => exact ⟨Finset.Subset.refl _,by simp⟩
  | @cons a b c U V W d remaining t _ advance _ _ ih =>
    have first := (charge_level advance).1
    refine ⟨Finset.Subset.trans ih.1 first,?_⟩
    rw [ih.2,advance.teeth,Set.union_assoc,← Set.image_union,← free_difference first ih.1]

/-- An old assigned rod stays assigned. This restores the rod identity
from persistence of its bar and uniqueness of that bar in the new drawing. -/
theorem advance_assigned (advance : Advance g policy h d k) :
    h.A.D \ h.A.M ⊆ k.A.D \ k.A.M := by
  intro j hj
  have bar : j.bar ∈ Rod.bar '' (k.A.D \ k.A.M) := by
    rw [advance.teeth]
    exact Or.inl (Set.mem_image_of_mem _ hj)
  obtain ⟨b,hb,eq⟩ := bar
  have identity : b = j := by
    by_contra different
    exact no_parallel (k.A.plan.diagram.generic b hb.1 j (advance.keeps hj.1) different)
      (congrArg Segment.vertical eq) 0 0 (congrArg (fun t : Segment => along t 0) eq)
  exact identity ▸ hb

/-- A trail with its ordered list of common levels and corresponding
strip sheets. Visits include the first and last level. -/
inductive TrailHistory (g : Rules ι) (policy : Policy S B m s α) :
    Level S B m s → Sheet m s → List ℕ → Level S B m s → Sheet m s → ℕ →
      List (Level S B m s × Sheet m s) → Prop
  | nil {h : Level S B m s} {X : Sheet m s} :
      presents h.book X → TrailHistory g policy h X [] h X 0 [(h,X)]
  | cons {h k t : Level S B m s} {X Y Z : Sheet m s} {d total : ℕ} {ds : List ℕ}
      {visits : List (Level S B m s × Sheet m s)} :
      presents h.book X → Advance g policy h d k → followsLevel h k d X Y →
      TrailHistory g policy k Y ds t Z total visits →
      TrailHistory g policy h X (d :: ds) t Z (k.A.M.ncard + total) ((h,X) :: visits)

theorem trail_history (tr : Trail g policy h X ds k Y total) :
    ∃ visits, TrailHistory g policy h X ds k Y total visits := by
  induction tr with
  | nil present => exact ⟨_,TrailHistory.nil present⟩
  | cons present advance follow _ ih =>
    obtain ⟨visits,history⟩ := ih
    exact ⟨_,TrailHistory.cons present advance follow history⟩

theorem history_trail {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy h X ds k Y total visits) :
    Trail g policy h X ds k Y total := by
  induction hist with
  | nil present => exact Trail.nil present
  | cons present advance step _ ih => exact Trail.cons present advance step ih

theorem history_present {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy h X ds k Y total visits)
    (p : Level S B m s × Sheet m s) (hp : p ∈ visits) : presents p.1.book p.2 := by
  induction hist with
  | nil present =>
    obtain rfl := List.mem_singleton.mp hp
    exact present
  | cons present _ _ _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact present
    · exact ih hp

theorem history_endpoints {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy h X ds k Y total visits) :
    (h,X) ∈ visits ∧ (k,Y) ∈ visits := by
  induction hist with
  | nil => simp
  | cons _ _ _ _ ih => exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ ih.2⟩

theorem history_assigned {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy h X ds k Y total visits)
    (p : Level S B m s × Sheet m s) (hp : p ∈ visits) :
    p.1.A.D \ p.1.A.M ⊆ k.A.D \ k.A.M := by
  induction hist generalizing p with
  | nil =>
    obtain rfl := List.mem_singleton.mp hp
    exact Set.Subset.rfl
  | cons _ advance _ tail ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (advance_assigned advance).trans (ih _ (history_endpoints tail).1)
    · exact ih _ hp

def missingAt (h : Level S B m s) (X : Sheet m s) (v : Fin m) : Set Rod :=
  {j ∈ h.A.D \ h.A.M | ¬represented h.A h.book.R (protectedPairs (X.layers v)) j}

/-- A rod is charged if it is missing at any visit, even if a later
version update recovers its representation. -/
def everMissing (visits : List (Level S B m s × Sheet m s)) (v : Fin m) : Set Rod :=
  {j | ∃ p ∈ visits, j ∈ missingAt p.1 p.2 v}

omit [DecidableEq ι] in
theorem missing_at_finite (h : Level S B m s) (X : Sheet m s) (v : Fin m) :
    (missingAt h X v).Finite :=
  h.A.plan.diagram.finite.subset (fun _ hj => hj.1.1)

omit [DecidableEq ι] in
private theorem ever_missing_cons (p : Level S B m s × Sheet m s)
    (visits : List (Level S B m s × Sheet m s)) (v : Fin m) :
    everMissing (p :: visits) v = missingAt p.1 p.2 v ∪ everMissing visits v := by
  ext j
  simp [everMissing,List.mem_cons,or_and_right,exists_or]

omit [DecidableEq ι] in
/-- A tooth outside the fixed exclusion set is represented at every
visit where it is assigned. -/
theorem represented_at_clean_visit {visits : List (Level S B m s × Sheet m s)}
    {p : Level S B m s × Sheet m s} (hp : p ∈ visits) {v : Fin m} {j : Rod}
    (assigned : j ∈ p.1.A.D \ p.1.A.M) (clean : j ∉ everMissing visits v) :
    represented p.1.A p.1.book.R (protectedPairs (p.2.layers v)) j := by
  by_contra missing
  exact clean ⟨p,hp,assigned,missing⟩

theorem history_missing_assigned {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy h X ds k Y total visits) (v : Fin m) :
    everMissing visits v ⊆ k.A.D \ k.A.M := by
  rintro j ⟨p,hp,hj⟩
  exact history_assigned hist p hp hj.1

/-- Each newly missing tooth is an unrepresented new eligible tooth
or a tooth with an arm discarded in the current geometry. -/
theorem follow_missing_extra (advance : Advance g policy h d k)
    (step : followsLevel h k d X Y) :
    s * (∑ v, (missingAt k Y v \ missingAt h X v).ncard) ≤
      (4*s) * (h.q.free.card - k.q.free.card) + (s*m*64) * k.A.M.ncard := by
  rcases step with ⟨rfl,_,rfl⟩ | ⟨_,_,_,_,_,geom,_,update,_⟩
  · simp
  let L := losses h.A k.A k.book.R (fun v => protectedPairs (Y.layers v))
  obtain ⟨discardFinite,discardBound⟩ := discarded_count geom
  have sub (v : Fin m) : missingAt k Y v \ missingAt h X v ⊆ L v ∪ discarded k.A := by
    rintro j ⟨⟨⟨inD,inTooth⟩,absent⟩,previous⟩
    by_cases bad : j ∈ discarded k.A
    · exact Or.inr bad
    by_cases old : j ∈ h.A.D
    · have oldTooth : j ∉ h.A.M := fun spoke => inTooth (advance.marks spoke)
      have prior : represented h.A h.book.R (protectedPairs (X.layers v)) j := by
        by_contra notPrior
        exact previous ⟨⟨old,oldTooth⟩,notPrior⟩
      exact (absent (update.retained v j prior bad)).elim
    · exact Or.inl ⟨⟨⟨inD,inTooth⟩,old,bad⟩,absent⟩
  have each (v : Fin m) :
      (missingAt k Y v \ missingAt h X v).ncard ≤ (L v).ncard + (discarded k.A).ncard :=
    (Set.ncard_le_ncard (sub v) ((update.finite v).union discardFinite)).trans (Set.ncard_union_le _ _)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => each v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have lost : s * (∑ v, (L v).ncard) ≤ (4*s) * (h.q.free.card - k.q.free.card) := by
    have bound := update.loss
    rwa [Finset.card_sdiff_of_subset (charge_level advance).1] at bound
  have disc := Nat.mul_le_mul_left (s*m) discardBound
  calc
    _ ≤ s * ((∑ v, (L v).ncard) + m * (discarded k.A).ncard) := Nat.mul_le_mul_left _ sum
    _ = s * (∑ v, (L v).ncard) + (s*m) * (discarded k.A).ncard := by
      rw [Nat.mul_add,Nat.mul_assoc]
    _ ≤ (4*s) * (h.q.free.card - k.q.free.card) + (s*m*64) * k.A.M.ncard := by
      simpa only [Nat.mul_assoc] using Nat.add_le_add lost disc

/-- The charges cover all teeth that fail at any visit after the first,
excluding those already missing at the first visit. -/
theorem history_extra_cost {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy h X ds k Y total visits) :
    s * (∑ v, (everMissing visits v \ missingAt h X v).ncard) ≤
      (4*s) * (h.q.free.card - k.q.free.card) + (s*m*64) * total := by
  induction hist with
  | nil =>
    simp [everMissing]
  | @cons a b c U V W d remaining t tail _ advance step history ih =>
    have first := follow_missing_extra advance step
    have ab := (charge_level advance).1
    have bc := (trail_assigned (history_trail history)).1
    have drop : a.q.free.card - c.q.free.card =
        a.q.free.card - b.q.free.card + (b.q.free.card - c.q.free.card) := by
      have one := Finset.card_le_card ab
      have two := Finset.card_le_card bc
      omega
    have revSubset (v : Fin m) :
        everMissing ((a,U) :: tail) v \ missingAt a U v ⊆
          (everMissing tail v \ missingAt b V v) ∪ (missingAt b V v \ missingAt a U v) := by
      rw [ever_missing_cons]
      rintro j ⟨hit,away⟩
      rcases hit with initial | later
      · exact (away initial).elim
      by_cases old : j ∈ missingAt b V v
      · exact Or.inr ⟨old,away⟩
      · exact Or.inl ⟨later,old⟩
    have tailFinite (v : Fin m) : (everMissing tail v).Finite :=
      c.A.plan.diagram.finite.subset ((history_missing_assigned history v).trans Set.sdiff_subset)
    have each (v : Fin m) :=
      (Set.ncard_le_ncard (revSubset v)
        ((tailFinite v).sdiff.union (missing_at_finite b V v).sdiff)).trans
        (Set.ncard_union_le _ _)
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => each v)
    rw [Finset.sum_add_distrib] at sum
    have scaled := Nat.mul_le_mul_left s sum
    rw [Nat.mul_add] at scaled
    rw [drop,Nat.mul_add,Nat.mul_add]
    omega

theorem history_missing_cost {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy h X ds k Y total visits) :
    (∀ v, (everMissing visits v).Finite) ∧
      s * (∑ v, (everMissing visits v).ncard) ≤ s * (∑ v, missingPairs h.book X.layers v) +
        (4*s) * (h.q.free.card - k.q.free.card) + (s*m*64) * total := by
  have fin (v : Fin m) :=
    k.A.plan.diagram.finite.subset ((history_missing_assigned hist v).trans Set.sdiff_subset)
  refine ⟨fin,?_⟩
  have each (v : Fin m) : (everMissing visits v).ncard ≤
      (missingAt h X v).ncard + (everMissing visits v \ missingAt h X v).ncard := by
    have subset : everMissing visits v ⊆ missingAt h X v ∪ (everMissing visits v \ missingAt h X v) := by
      intro j hj
      by_cases hm : j ∈ missingAt h X v
      · exact Or.inl hm
      · exact Or.inr ⟨hj,hm⟩
    exact (Set.ncard_le_ncard subset ((missing_at_finite h X v).union (fin v).sdiff)).trans
      (Set.ncard_union_le _ _)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => each v)
  rw [Finset.sum_add_distrib] at sum
  have scaled := Nat.mul_le_mul_left s sum
  rw [Nat.mul_add] at scaled
  have bound := history_extra_cost hist
  change s * (∑ v, (everMissing visits v).ncard) ≤ s * (∑ v, (missingAt h X v).ncard) +
    (4*s) * (h.q.free.card - k.q.free.card) + (s*m*64) * total
  omega

/-- One version and a single finite set of excluded rods suffice for
all the visits of the realized threshold schedule. -/
theorem trail_ever_best (hm : 0 < m) (init : Initial h.A h.book)
    (tr : Trail g policy h X ds k Y total) :
    ∃ (visits : List (Level S B m s × Sheet m s)) (v : Fin m),
      TrailHistory g policy h X ds k Y total visits ∧ (everMissing visits v).Finite ∧
      (s*m) * (everMissing visits v).ncard ≤
        (4*s) * (h.q.free.card - k.q.free.card) + (s*m*64) * total := by
  obtain ⟨visits,hist⟩ := trail_history tr
  obtain ⟨finite,cost⟩ := history_missing_cost hist
  obtain ⟨v,best⟩ := best_spent hm (fun v => (everMissing visits v).ncard)
  have zero (u : Fin m) : missingPairs h.book X.layers u = 0 := by simp [missingPairs,init.rods]
  simp only [zero,Finset.sum_const_zero,Nat.mul_zero,Nat.zero_add] at cost
  refine ⟨visits,v,hist,finite v,?_⟩
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left s best).trans cost

end Lax610153Proofs
