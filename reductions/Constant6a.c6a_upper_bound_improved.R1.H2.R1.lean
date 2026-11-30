import OMAReductions.R_Constant6a_c6a_upper_bound_improved_R1

/-!
A strict upper bound `Constant6a.C6a < 1 / 2` (and hence `Constant6a.C6a ≠ 1 / 2`)
splits into two parts:
1. `H1`: existence of a nonempty finite union-closed family `A ≠ {∅}` in which every
   element appears in strictly fewer than half of the sets.
2. `H2`: translating any such finite combinatorial counterexample into the supremum
   inequality `Constant6a.C6a < 1 / 2`.
-/

-- Credit: @LiJiaHua1024

namespace OMA.R_Constant6a_c6a_upper_bound_improved_R1_H2_R1

/-- Existence of a nonempty union-closed family `A ≠ {∅}` whose maximum element
frequency is strictly less than `1 / 2`. -/
def H1 : Prop :=
  ∃ A : Finset (Finset ℕ), A.Nonempty ∧ A ≠ {∅} ∧
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) ∧
    ∀ i : ℕ, 2 * (A.filter (fun x => i ∈ x)).card < A.card

/-- Any nonempty union-closed family `A ≠ {∅}` in which every element lies in strictly
fewer than half of the sets forces `Constant6a.C6a < 1 / 2`. -/
def H2 : Prop :=
  ∀ A : Finset (Finset ℕ), A.Nonempty → A ≠ {∅} →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
    (∀ i : ℕ, 2 * (A.filter (fun x => i ∈ x)).card < A.card) →
    Constant6a.C6a < 1 / 2

theorem main : H1 → H2 → OMA.R_Constant6a_c6a_upper_bound_improved_R1.H2 := by
  intro h1 h2
  obtain ⟨A, hne, hneq, huc, hlt⟩ := h1
  exact ne_of_lt (h2 A hne hneq huc hlt)

end OMA.R_Constant6a_c6a_upper_bound_improved_R1_H2_R1
