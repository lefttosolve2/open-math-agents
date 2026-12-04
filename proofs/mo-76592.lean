import OMAStatements.S_mo_76592
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by
  intro α _ S θ
  have h1 : ∑ i ∈ S, Complex.exp (Complex.I * θ i)
      = (S.card : ℂ) + ∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have h2 : ‖∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1)‖ ≤ ∑ i ∈ S, |θ i| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ i)
    rwa [Real.norm_eq_abs] at h
  have h3 : ‖(S.card : ℂ)‖ - ‖∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1)‖
      ≤ ‖(S.card : ℂ) + ∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1)‖ := by
    have h := norm_sub_norm_le (S.card : ℂ) (-∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1))
    rwa [norm_neg, sub_neg_eq_add] at h
  rw [Complex.norm_natCast] at h3
  rw [h1]
  linarith
