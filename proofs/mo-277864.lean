import OMAStatements.S_mo_277864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_277864.main := by
  intro n k ℓ hk hkn
  have hn : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 < Real.sin (Real.pi * k / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hn]
    nlinarith [Real.pi_pos]
  set z := Complex.exp (Complex.I * ((2 * Real.pi * k / n : ℝ) : ℂ)) with hzdef
  have hpow : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I / n) ^ (j * k) = z ^ j := by
    intro j
    rw [mul_comm j k, pow_mul, ← Complex.exp_nat_mul, hzdef]
    congr 2
    push_cast
    ring
  have hz1 : ‖z - 1‖ = 2 * Real.sin (Real.pi * k / n) := by
    rw [hzdef, Complex.norm_exp_I_mul_ofReal_sub_one,
      show (2 * Real.pi * k / n : ℝ) / 2 = Real.pi * k / n by ring, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hzne : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hz1
    linarith
  have hzl : ‖z ^ ℓ - 1‖ = |2 * Real.sin (Real.pi * ℓ * k / n)| := by
    rw [hzdef, ← Complex.exp_nat_mul,
      show (ℓ : ℂ) * (Complex.I * ((2 * Real.pi * k / n : ℝ) : ℂ)) =
        Complex.I * ((2 * Real.pi * ℓ * k / n : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal_sub_one,
      show (2 * Real.pi * ℓ * k / n : ℝ) / 2 = Real.pi * ℓ * k / n by ring, Real.norm_eq_abs]
  simp_rw [hpow]
  rw [geom_sum_eq hzne, norm_div, hzl, hz1, div_pow, sq_abs, mul_pow, mul_pow, div_pow]
  exact mul_div_mul_left _ _ (by norm_num)
