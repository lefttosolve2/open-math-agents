import OMAStatements.S_mse_2326259
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2326259.main := by
  have key : ∀ (R : Type) [CommRing R], (Ideal.span {Polynomial.X ^ 2, Polynomial.X + 1} : Ideal (Polynomial R)) = ⊤ := by
    intro R _
    rw [Ideal.eq_top_iff_one]
    have h : 1 * Polynomial.X ^ 2 + (1 - Polynomial.X) * (Polynomial.X + 1) = (1 : Polynomial R) := by ring
    have hm : 1 * Polynomial.X ^ 2 + (1 - Polynomial.X) * (Polynomial.X + 1) ∈ (Ideal.span {Polynomial.X ^ 2, Polynomial.X + 1} : Ideal (Polynomial R)) :=
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))) (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    rwa [h] at hm
  rw [key ℤ, key ℚ]
  exact ⟨⟨⟨1, Ideal.span_singleton_one.symm⟩⟩, ⟨⟨1, Ideal.span_singleton_one.symm⟩⟩⟩
