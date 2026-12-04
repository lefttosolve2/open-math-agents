import OMAStatements.S_mo_277864
import Mathlib

-- mo-277864: geometric sum of z = exp(2 pi i k / n), z different from 1, together with
-- the norm identity for exp(i t) - 1.

namespace OMA.P_mo_277864

open Complex

lemma normsq_exp_sub_one (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * I) - 1‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (Complex.exp ((t : ℂ) * I) - 1).re = Real.cos t - 1 := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp ((t : ℂ) * I) - 1).im = Real.sin t := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have h2 : t = 2 * (t / 2) := by ring
  conv_lhs => rw [h2, Real.cos_two_mul, Real.sin_two_mul]
  have := Real.sin_sq_add_cos_sq (t / 2)
  nlinarith [this]

end OMA.P_mo_277864

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_277864.main := by
  intro n k ℓ hk hkn
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set θ : ℝ := 2 * Real.pi * k / n with hθ
  have hz : ∀ j : ℕ, Complex.exp (2 * Real.pi * I / n) ^ (j * k) =
      Complex.exp ((θ : ℂ) * I) ^ j := by
    intro j
    rw [mul_comm j k, pow_mul, ← Complex.exp_nat_mul]
    congr 2
    rw [hθ]; push_cast; ring
  simp only [hz]
  have hs : 0 < Real.sin (Real.pi * k / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hn]
      have : (k : ℝ) < n := by exact_mod_cast hkn
      nlinarith [Real.pi_pos]
  have hden : ‖Complex.exp ((θ : ℂ) * I) - 1‖ ^ 2 = 4 * Real.sin (Real.pi * k / n) ^ 2 := by
    rw [OMA.P_mo_277864.normsq_exp_sub_one]
    congr 2
    rw [hθ]; ring
  have hne : Complex.exp ((θ : ℂ) * I) ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hden
    have : 0 < 4 * Real.sin (Real.pi * k / n) ^ 2 := by positivity
    norm_num at hden
    linarith
  rw [geom_sum_eq hne, norm_div, div_pow, hden, ← Complex.exp_nat_mul]
  have e : (ℓ : ℂ) * ((θ : ℂ) * I) = (((ℓ : ℝ) * θ : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, OMA.P_mo_277864.normsq_exp_sub_one]
  have e2 : (ℓ : ℝ) * θ / 2 = Real.pi * ℓ * k / n := by rw [hθ]; ring
  rw [e2]
  field_simp
