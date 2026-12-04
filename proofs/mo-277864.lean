import OMAStatements.S_mo_277864
import Mathlib

-- Problem: An Optimization Problem for Exponential Polynomials
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- The sum is a geometric sum with ratio w = exp(i t), t = 2 pi k / n, and
-- |exp(i s) - 1|^2 = 4 sin(s/2)^2 for every real s.

namespace MO277864

lemma key (t : ℝ) : ‖Complex.exp (t * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
  have h1 := Real.sin_sq_eq_half_sub (t / 2)
  have h2 := Real.sin_sq_add_cos_sq t
  rw [show 2 * (t / 2) = t by ring] at h1
  linear_combination h2 - 4 * h1

end MO277864

theorem OMA.solution : type_of% @OMA.S_mo_277864.main := by
  intro n k l hk hkn
  have hn : (0 : ℝ) < n := by exact_mod_cast (lt_trans hk hkn)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  set θ : ℝ := 2 * Real.pi * k / n with hθ
  have e1 : (l * θ : ℝ) / 2 = Real.pi * l * k / n := by rw [hθ]; ring
  have e2 : θ / 2 = Real.pi * k / n := by rw [hθ]; ring
  have hw : Complex.exp (2 * Real.pi * Complex.I / n) ^ k = Complex.exp (θ * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [hθ]; push_cast; ring
  have hwl : Complex.exp (θ * Complex.I) ^ l = Complex.exp ((l * θ : ℝ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  have hsum : ∑ j ∈ Finset.range l, Complex.exp (2 * Real.pi * Complex.I / n) ^ (j * k)
      = ∑ j ∈ Finset.range l, Complex.exp (θ * Complex.I) ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul', hw]
  have hpos : 0 < Real.sin (θ / 2) := by
    rw [e2]
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos (mul_pos Real.pi_pos hk') hn
    · rw [div_lt_iff₀ hn]
      exact mul_lt_mul_of_pos_left hkn' Real.pi_pos
  have hne : Complex.exp (θ * Complex.I) ≠ 1 := by
    intro h
    have h1 := MO277864.key θ
    rw [h, sub_self, norm_zero] at h1
    nlinarith [hpos]
  rw [hsum, geom_sum_eq hne, norm_div, div_pow, hwl, MO277864.key, MO277864.key, e1, e2]
  rw [div_pow, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
