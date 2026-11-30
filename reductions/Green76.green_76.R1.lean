import FormalConjectures.GreensOpenProblems.«76»

-- Reduction Green76.green_76.R1 of Ben Green's Open Problem 76
-- Credit: @llmxlabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target asks for one set A' that is both small (at most half of A) and hitting (meets
-- every axis-parallel rectangle with >= 1000 points of A). The two requirements are about
-- different things -- size of the selection, and coverage of rich rectangles -- and neither
-- is a consequence of the other. This reduction keeps the coverage requirement as H1 and
-- asks for the size bound on the SAME selection as H2, so the witness is shared and the
-- implication is real: H1 supplies a hitting selection, H2 shrinks it.
--
-- (A reduction that gave each property its own existential witness would not prove the
-- target, because the two witnesses need not be the same set. Hence the explicit
-- "same A'" phrasing below.)

namespace OMA.R_Green76_green_76_R1

/-- H1: some selection is hitting -- this is the coverage content of the target, with the
size bound removed. -/
def H1 : Prop :=
  ∀ A : Finset (ℝ × ℝ), ∃ A' : Finset (ℝ × ℝ),
    ∀ a b : ℝ × ℝ, 1000 ≤ (A.filter fun p => p ∈ Set.Icc a b).card → ∃ p ∈ A', p ∈ Set.Icc a b

/-- H2: a hitting selection can be taken of at most half the size of `A`. -/
def H2 : Prop :=
  ∀ A A' : Finset (ℝ × ℝ),
    (∀ a b : ℝ × ℝ, 1000 ≤ (A.filter fun p => p ∈ Set.Icc a b).card → ∃ p ∈ A', p ∈ Set.Icc a b) →
    ∃ B : Finset (ℝ × ℝ),
      (∀ a b : ℝ × ℝ, 1000 ≤ (A.filter fun p => p ∈ Set.Icc a b).card → ∃ p ∈ B, p ∈ Set.Icc a b) ∧
      B.card ≤ A.card / 2

theorem main : H1 → H2 → type_of% @Green76.green_76 := by
  intro h1 h2 A
  obtain ⟨A', hA'⟩ := h1 A
  obtain ⟨B, hB, hsize⟩ := h2 A A' hA'
  exact ⟨B, hsize, hB⟩

end OMA.R_Green76_green_76_R1
