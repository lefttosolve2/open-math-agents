import OMAStatements.S_mo_277864
import Mathlib

open OMA.S_mo_277864

theorem OMA.solution : type_of% @OMA.S_mo_277864.main := by
  intro n k ℓ hk hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_trans hk hkn
  have hnorm_sq : ∀ t : ℝ, ‖Complex.exp ((2 * t : ℝ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin t ^ 2 := by
    intro t
    have hre : (Complex.exp ((2 * t : ℝ) * Complex.I) - 1).re = Real.cos (2 * t) - 1 := by
      rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have him : (Complex.exp ((2 * t : ℝ) * Complex.I) - 1).im = Real.sin (2 * t) := by
      rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination 4 * (Real.cos t ^ 2 - 1) * Real.sin_sq_add_cos_sq t
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  let z : ℂ := ω ^ k
  have hz_eq : z = Complex.exp ((2 * (Real.pi * k / n) : ℝ) * Complex.I) := by
    dsimp [z, ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hz_pow : z ^ ℓ = Complex.exp ((2 * (Real.pi * ℓ * k / n) : ℝ) * Complex.I) := by
    rw [hz_eq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum : (∑ j ∈ Finset.range ℓ, ω ^ (j * k)) = ∑ j ∈ Finset.range ℓ, z ^ j := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_comm j k, pow_mul]
  rw [hsum]
  have hgeom : (∑ j ∈ Finset.range ℓ, z ^ j) * (z - 1) = z ^ ℓ - 1 := geom_sum_mul z ℓ
  have hmul_sq : ‖∑ j ∈ Finset.range ℓ, z ^ j‖ ^ 2 * ‖z - 1‖ ^ 2 = ‖z ^ ℓ - 1‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul, hgeom]
  rw [hz_pow, hnorm_sq, show ‖z - 1‖ ^ 2 = 4 * Real.sin (Real.pi * k / n) ^ 2 by
    rw [hz_eq, hnorm_sq]] at hmul_sq
  have hθ_pos : 0 < Real.pi * k / n := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  have hθ_lt : Real.pi * k / n < Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    have hkn' : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (Real.pi * k / n) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hsin_ne)]
  linarith
