import OMAStatements.S_mo_76592
import Mathlib

open OMA.S_mo_76592

theorem S8_cos_ge (x : ℝ) : 1 - |x| ≤ Real.cos x := by
  rcases le_or_gt |x| 2 with h | h
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
    have h2 : x ^ 2 / 2 ≤ |x| := by
      have : x ^ 2 = |x| * |x| := by rw [← sq_abs]; ring
      rw [this]; nlinarith [abs_nonneg x]
    linarith
  · have := Real.neg_one_le_cos x
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by
  intro α _ S θ
  have hre : (∑ i ∈ S, Complex.exp (Complex.I * θ i)).re = ∑ i ∈ S, Real.cos (θ i) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.exp_re]
    simp
  have h1 : ∑ i ∈ S, (1 - |θ i|) ≤ ∑ i ∈ S, Real.cos (θ i) :=
    Finset.sum_le_sum fun i _ => S8_cos_ge (θ i)
  have h2 := Complex.re_le_norm (∑ i ∈ S, Complex.exp (Complex.I * θ i))
  rw [Finset.sum_sub_distrib] at h1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  linarith
