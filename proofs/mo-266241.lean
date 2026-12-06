import OMAStatements.S_mo_266241
import Mathlib

/-!
# Proof for MathOverflow 266241

Proves `OMA.S_mo_266241.main` by showing that `reachable skip groups s` characterizes the
exact set of `(Finset V × ℕ)` pairs attainable via `applyChoices s cs` for `valid skip groups cs`,
by structural induction on `groups`.
-/

namespace OMA.P_mo_266241

open OMA.S_mo_266241

private lemma mem_reachable_iff {V : Type} [DecidableEq V] (skip : Bool) :
    ∀ (groups : List (Finset (Finset V))) (s p : Finset V × ℕ),
      p ∈ reachable skip groups s ↔
        ∃ cs, valid skip groups cs ∧ applyChoices s cs = p
  | [], s, p => by
    simp only [reachable, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[], trivial, rfl⟩
    · rintro ⟨cs, hval, happ⟩
      cases cs with
      | nil => exact happ.symm
      | cons _ _ => simp [valid] at hval
  | A :: rest, s, p => by
    have ih := fun s' => mem_reachable_iff skip rest s' p
    cases skip with
    | false =>
      simp only [reachable, Bool.false_eq_true, ↓reduceIte, Finset.mem_biUnion]
      constructor
      · rintro ⟨B, hB, hp⟩
        obtain ⟨cs, hval, happ⟩ := (ih (s.1 ∪ B, s.2 + 1)).mp hp
        exact ⟨some B :: cs, ⟨hB, hval⟩, happ⟩
      · rintro ⟨cs, hval, happ⟩
        cases cs with
        | nil => simp [valid] at hval
        | cons b bs =>
          cases b with
          | none => simp [valid] at hval
          | some B =>
            rcases hval with ⟨hB, hval⟩
            exact ⟨B, hB, (ih (s.1 ∪ B, s.2 + 1)).mpr ⟨bs, hval, happ⟩⟩
    | true =>
      simp only [reachable, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion]
      constructor
      · rintro (⟨B, hB, hp⟩ | hp)
        · obtain ⟨cs, hval, happ⟩ := (ih (s.1 ∪ B, s.2 + 1)).mp hp
          exact ⟨some B :: cs, ⟨hB, hval⟩, happ⟩
        · obtain ⟨cs, hval, happ⟩ := (ih s).mp hp
          exact ⟨none :: cs, ⟨rfl, hval⟩, happ⟩
      · rintro ⟨cs, hval, happ⟩
        cases cs with
        | nil => simp [valid] at hval
        | cons b bs =>
          cases b with
          | none =>
            rcases hval with ⟨_, hval⟩
            exact Or.inr ((ih s).mpr ⟨bs, hval, happ⟩)
          | some B =>
            rcases hval with ⟨hB, hval⟩
            exact Or.inl ⟨B, hB, (ih (s.1 ∪ B, s.2 + 1)).mpr ⟨bs, hval, happ⟩⟩

private theorem proof_main :
    ∀ {V : Type} [DecidableEq V] (U : Finset V) (groups : List (Finset (Finset V))),
      (∀ A ∈ groups, ∀ B ∈ A, B ⊆ U) →
      let coverCosts := ((reachable true groups (∅, 0)).filter fun p => p.1 = U).image Prod.snd
      let sizes := (reachable false groups (∅, 0)).image fun p => p.1.card
      (∀ n : ℕ, n ∈ coverCosts ↔
        ∃ cs, valid true groups cs ∧ applyChoices (∅, 0) cs = (U, n)) ∧
      (∀ n : ℕ, n ∈ sizes ↔
        ∃ cs, valid false groups cs ∧ (applyChoices (∅, 0) cs).1.card = n) := by
  intro V _ U groups _
  dsimp only
  constructor
  · intro n
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨fst, snd⟩, ⟨hp, hfst⟩, hsnd⟩
      dsimp only at hfst hsnd
      subst hfst hsnd
      exact (mem_reachable_iff true groups (∅, 0) (fst, snd)).mp hp
    · rintro ⟨cs, hval, happ⟩
      refine ⟨(U, n), ⟨(mem_reachable_iff true groups (∅, 0) (U, n)).mpr ⟨cs, hval, happ⟩, rfl⟩, rfl⟩
  · intro n
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, hcard⟩
      obtain ⟨cs, hval, happ⟩ := (mem_reachable_iff false groups (∅, 0) p).mp hp
      exact ⟨cs, hval, by rw [happ]; exact hcard⟩
    · rintro ⟨cs, hval, hcard⟩
      exact ⟨applyChoices (∅, 0) cs,
        (mem_reachable_iff false groups (∅, 0) _).mpr ⟨cs, hval, rfl⟩, hcard⟩

end OMA.P_mo_266241

/-- Proves `OMA.S_mo_266241.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_266241.main :=
  @OMA.P_mo_266241.proof_main
