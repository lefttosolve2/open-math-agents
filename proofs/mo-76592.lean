import OMAStatements.S_mo_76592
import Mathlib

-- The norm dominates the real part, which is the sum of cos (θ i); and cos x >= 1 - |x|
-- (from cos x >= 1 - x^2/2 when |x| <= 2, and cos x >= -1 otherwise).

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by
  intro α _ S θ
  have hcos : ∀ x : ℝ, 1 - |x| ≤ Real.cos x := by
    intro x
    rcases le_or_gt |x| 2 with h | h
    · have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
      have h2 : x ^ 2 / 2 ≤ |x| := by
        have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        rw [this]
        nlinarith [abs_nonneg x]
      linarith
    · linarith [Real.neg_one_le_cos x]
  have hre : (∑ i ∈ S, Complex.exp (Complex.I * θ i)).re = ∑ i ∈ S, Real.cos (θ i) := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  calc (S.card : ℝ) - ∑ i ∈ S, |θ i| = ∑ i ∈ S, (1 - |θ i|) := by
        rw [Finset.sum_sub_distrib]; simp
    _ ≤ ∑ i ∈ S, Real.cos (θ i) := Finset.sum_le_sum fun i _ => hcos (θ i)
    _ = (∑ i ∈ S, Complex.exp (Complex.I * θ i)).re := hre.symm
    _ ≤ ‖∑ i ∈ S, Complex.exp (Complex.I * θ i)‖ := Complex.re_le_norm _
