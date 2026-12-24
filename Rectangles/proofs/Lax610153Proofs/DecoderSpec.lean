import Lax610153.BitDecoder

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.BitDecoder Lax610153.Computing Lax610153.Definitions

/-- Parsing a represented tree leaves the following bits unchanged. -/
theorem parse_tree_prefix (t : T) (tail : List Bool) {fuel : ℕ}
    (enough : (bits t).length ≤ fuel) : parseTree fuel (bits t ++ tail) = some (t,tail) := by
  induction t generalizing fuel tail with
  | z =>
    cases fuel with
    | zero => simp [bits] at enough
    | succ _ => rfl
  | p a b ihA ihB =>
    cases fuel with
    | zero => simp [bits] at enough
    | succ remaining =>
      have total : (bits a).length + (bits b).length ≤ remaining := by
        simp only [bits, List.length_cons, List.length_append] at enough
        omega
      have first := ihA (bits b ++ tail) (fuel := remaining) (by omega)
      have next := ihB tail (fuel := remaining) (by omega)
      simp [bits, List.append_assoc, parseTree, first, next]

/-- Every successful prefix parse accounts for exactly the initial bits it consumed. -/
theorem parse_tree_sound {fuel : ℕ} {xs tail : List Bool} {t : T}
    (h : parseTree fuel xs = some (t,tail)) : xs = bits t ++ tail := by
  induction fuel generalizing xs tail t with
  | zero => simp [parseTree] at h
  | succ fuel ih =>
    cases xs with
    | nil => simp [parseTree] at h
    | cons tag xs =>
      cases tag
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rfl
      · rw [parseTree] at h
        obtain ⟨⟨a,afterA⟩, parsedA, rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨b,afterB⟩, parsedB, done⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
        rw [ih parsedA, ih parsedB]
        simp [bits, List.append_assoc]

theorem bits_injective : Function.Injective bits := by
  intro a b eq
  have left := parse_tree_prefix a [] (fuel := (bits b).length) (by rw [eq])
  have right := parse_tree_prefix b [] (fuel := (bits b).length) le_rfl
  simp only [List.append_nil, eq] at left
  simp only [List.append_nil] at right
  exact (Prod.mk.inj (Option.some.inj (left.symm.trans right))).1

private theorem read_unary_complete (k : ℕ) : readUnary (unary k) = some k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [readUnary, unary, ih]

private theorem read_unary_sound {t : T} {k : ℕ} (h : readUnary t = some k) : unary k = t := by
  induction t generalizing k with
  | z =>
    have eq : 0 = k := Option.some.inj h
    subst k
    rfl
  | p a b ihA ihB =>
    cases a with
    | z =>
      obtain ⟨i, parse, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [unary, ihB parse]
    | p x y => simp [readUnary] at h

private theorem read_family_seq {n : ℕ} {l : List (Fin n)} {t : T}
    (code : seqCode l t) (unique : l.Nodup) : readFamily n t = some l.toFinset := by
  induction l generalizing t with
  | nil =>
    change t = .z at code
    subst t
    rfl
  | cons i l ih =>
    obtain ⟨a,b,index,rest,rfl⟩ := code
    change unary i.val = a at index
    subst a
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp unique
    have tail := ih rest nodup
    simp [readFamily, read_unary_complete, i.isLt, tail, fresh]

private theorem read_family_sound {n : ℕ} {s : Family n} {t : T}
    (h : readFamily n t = some s) : Rep s t := by
  induction t generalizing s with
  | z =>
    have eq : (∅ : Family n) = s := Option.some.inj h
    subst s
    exact ⟨[], List.nodup_nil, by simp, rfl⟩
  | p a b ihA ihB =>
    rw [readFamily] at h
    obtain ⟨k, index, rest⟩ := Option.bind_eq_some_iff.mp h
    by_cases range : k < n
    · simp only [dif_pos range] at rest
      obtain ⟨u, members, out⟩ := Option.bind_eq_some_iff.mp rest
      let i : Fin n := ⟨k,range⟩
      change (if i ∈ u then none else some (insert i u)) = some s at out
      by_cases known : i ∈ u
      · simp [known] at out
      · have eq : insert i u = s := Option.some.inj (by simpa only [if_neg known] using out)
        subst s
        obtain ⟨l,unique,member,code⟩ := ihB members
        refine ⟨i :: l, List.nodup_cons.mpr ⟨(fun found => known ((member i).mp found)),unique⟩,
          ?_, a,b,read_unary_sound index,code,rfl⟩
        intro j
        rw [List.mem_cons, Finset.mem_insert, member]
    · simp [range] at rest

theorem decode_answer {n : ℕ} {s : Family n} {t : T} (h : Rep s t) :
    decodeAnswer n (bits t) = some s := by
  obtain ⟨l,unique,member,code⟩ := h
  have parse := parse_tree_prefix t [] (fuel := (bits t).length) le_rfl
  simp only [List.append_nil] at parse
  have eq : l.toFinset = s := Finset.ext (fun i => List.mem_toFinset.trans (member i))
  simpa only [decodeAnswer, parse, eq] using read_family_seq code unique

/-- The decoder accepts exactly complete encodings of duplicate-free families
of indices below the given input size. -/
theorem decode_answer_iff {n : ℕ} {s : Family n} {xs : List Bool} :
    decodeAnswer n xs = some s ↔ ∃ t, bits t = xs ∧ Rep s t := by
  constructor
  · intro h
    cases parse : parseTree xs.length xs with
    | none => simp [decodeAnswer, parse] at h
    | some parsed =>
      obtain ⟨t,tail⟩ := parsed
      cases tail with
      | nil =>
        have parsedBits := parse_tree_sound parse
        exact ⟨t, by simpa using parsedBits.symm,
          read_family_sound (by simpa [decodeAnswer, parse] using h)⟩
      | cons a b => simp [decodeAnswer, parse] at h
  · rintro ⟨t,rfl,rep⟩
    exact decode_answer rep

end Lax610153Proofs
