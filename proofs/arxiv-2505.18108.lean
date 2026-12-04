import OMAStatements.S_arxiv_2505_18108
import Mathlib

open OMA.S_arxiv_2505_18108 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_18108.main := by
  intro R _ l N u x y d w c
  have h : adoIdeal (N := N) (adoRelations u x y w c) d (fun m => Polynomial.X ^ (2 * m) - 1) ≤
      adoIdeal (N := N) (adoRelations u x y w c) d (fun m => Polynomial.cyclotomic (2 * m) ℤ) := by
    unfold adoIdeal
    apply iInf_mono
    intro m
    apply sup_le_sup_left
    rw [Ideal.span_singleton_le_span_singleton]
    exact Polynomial.eval₂_dvd _ _ (Polynomial.cyclotomic.dvd_X_pow_sub_one _ _)
  exact ⟨h, Ideal.Quotient.factor_surjective h⟩
