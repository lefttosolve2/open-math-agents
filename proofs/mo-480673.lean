import OMAStatements.S_mo_480673
import Mathlib

-- Problem: mo-480673, L^2 norm on [0,1] of the lacunary sum of exp(2 pi i 2^n x), n = 0..N
-- Upstream: formal-conjectures statements/mo-480673.lean:0 (declaration OMA.S_mo_480673.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: the squared norm is the double sum of cos(2 pi (2^n - 2^m) x); off-diagonal terms integrate to 0.

theorem OMA.solution : type_of% @OMA.S_mo_480673.main := by
  intro N
  have hpt : ∀ x : ℝ, ‖∑ n ∈ Finset.range (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))‖ ^ 2 =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        Real.cos (2 * Real.pi * ((2 : ℝ) ^ n - (2 : ℝ) ^ m) * x) := by
    intro x
    have hterm : ∀ n : ℕ, Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ)) =
        Complex.exp (((2 * Real.pi * (2 : ℝ) ^ n * x : ℝ) : ℂ) * Complex.I) := by
      intro n
      congr 1
      push_cast
      ring
    simp only [hterm]
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Real.cos_sub]
    congr 1
    ring
  simp only [hpt]
  have hin : ∀ n ∈ Finset.range (N + 1), ∫ x in (0 : ℝ)..1, ∑ m ∈ Finset.range (N + 1),
      Real.cos (2 * Real.pi * ((2 : ℝ) ^ n - (2 : ℝ) ^ m) * x) = 1 := by
    intro n hn
    rw [intervalIntegral.integral_finset_sum
      (fun m _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn
      have hne : (2 : ℝ) ^ n ≠ (2 : ℝ) ^ m := fun h =>
        hmn (pow_right_injective₀ (by norm_num) (by norm_num) h).symm
      have hc : 2 * Real.pi * ((2 : ℝ) ^ n - (2 : ℝ) ^ m) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (sub_ne_zero.mpr hne)
      have hsin : Real.sin (2 * Real.pi * ((2 : ℝ) ^ n - (2 : ℝ) ^ m)) = 0 := by
        have e : 2 * Real.pi * ((2 : ℝ) ^ n - (2 : ℝ) ^ m) =
            ((2 ^ (n + 1) : ℕ) : ℝ) * Real.pi - ((2 ^ (m + 1) : ℕ) : ℝ) * Real.pi := by
          push_cast
          ring
        rw [e, Real.sin_sub, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
        ring
      rw [intervalIntegral.integral_comp_mul_left (fun y => Real.cos y) hc]
      simp only [mul_zero, mul_one, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul, hsin]
    · intro h
      exact absurd hn h
  rw [intervalIntegral.integral_finset_sum
    (fun n _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [Finset.sum_congr rfl hin]
  simp
