import OMAStatements.S_mo_287471
import Mathlib

open Polynomial ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_287471.main := by
  intro n hn
  refine ⟨1, fun _ => X ^ 2 + 1, ?_, ?_, ?_⟩
  · intro t
    rw [Matrix.map_one _ (Polynomial.eval_zero (x := (t : ℂ))) (Polynomial.eval_one (x := (t : ℂ)))]
    exact Matrix.PosDef.one
  · intro t
    rw [Matrix.diagonal_map (Polynomial.eval_zero (x := (t : ℂ)))]
    apply Matrix.PosDef.diagonal
    intro i
    have h : (0 : ℝ) < t ^ 2 + 1 := by positivity
    have h2 : ((t ^ 2 + 1 : ℝ) : ℂ) = Polynomial.eval (t : ℂ) (X ^ 2 + 1) := by
      simp
    rw [← h2]
    exact Complex.zero_lt_real.mpr h
  · rintro ⟨U, hU⟩
    have hdet := congrArg Matrix.det hU
    rw [Matrix.det_one, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hdet
    have hunit : IsUnit ((X ^ 2 + 1 : ℂ[X]) ^ n) := by
      apply IsUnit.of_mul_eq_one (U.det * (U.map (Polynomial.map (starRingEnd ℂ))).transpose.det)
      linear_combination hdet.symm
    have hu : IsUnit (X ^ 2 + 1 : ℂ[X]) := (isUnit_pow_iff hn.ne').mp hunit
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h2 : (X ^ 2 + 1 : ℂ[X]).natDegree = 2 := by
      compute_degree!
    omega
