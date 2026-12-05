import OMAStatements.S_arxiv_1803_09558
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_09558.main := by
  intro k _ p _ hp f hf hsupport
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C f) := by
    apply X_pow_sub_C_irreducible_of_prime hp
    intro b hb
    have h1 : f.order = p • b.order := by rw [← hb]; exact HahnSeries.order_pow b p
    have h2 : f.coeff f.order = 0 := by
      apply hsupport
      rw [h1]
      exact ⟨b.order, by simp⟩
    exact hf (HahnSeries.coeff_order_eq_zero.mp h2)
  haveI := Fact.mk hirr
  exact Field.toIsField _
