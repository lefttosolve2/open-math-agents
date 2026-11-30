import OMAReductions.R_oeis_a300002_R1
import Mathlib

/-! Two indices with equal values lie on a constant polynomial, a collision of degree 0. -/

theorem A300002Injective : ∀ a : ℕ → ℕ, OMA.S_oeis_a300002.IsLexEarliest a →
    Function.Injective a := by
  intro a h i j hij
  by_contra hne
  refine h.2.1 0 (Polynomial.C (a i : ℚ)) {i, j} ?_ ?_ ?_
  · simp
  · exact Finset.card_pair hne
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · rw [Finset.mem_singleton] at hx
      subst hx
      simp [hij]

theorem OMA.solution : OMA.R_oeis_a300002_R1.H1 := A300002Injective
