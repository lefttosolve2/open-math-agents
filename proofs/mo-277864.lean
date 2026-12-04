import OMAStatements.S_mo_277864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_277864.main := by
  intro n k ℓ hk hkn
  have hn : (0:ℝ) < n := by exact_mod_cast (lt_trans hk hkn)
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hknR : (k:ℝ) < n := by exact_mod_cast hkn
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsin : 0 < Real.sin (Real.pi * k / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hn]
      exact mul_lt_mul_of_pos_left hknR Real.pi_pos
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = Complex.exp (Complex.I * ((2 * Real.pi * k / n : ℝ) : ℂ)) :=
    ⟨_, rfl⟩
  have hpow : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I / n) ^ (j * k) = x ^ j := by
    intro j
    rw [hx, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hxl : x ^ ℓ = Complex.exp (Complex.I * ((2 * Real.pi * ℓ * k / n : ℝ) : ℂ)) := by
    rw [hx, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hx1 : ‖x - 1‖ = 2 * Real.sin (Real.pi * k / n) := by
    rw [hx, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
    have h2 : 2 * Real.pi * k / n / 2 = Real.pi * k / n := by ring
    rw [h2, abs_of_pos (by positivity)]
  have hxne : x ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hx1
    linarith
  have hxl1 : ‖x ^ ℓ - 1‖ = |2 * Real.sin (Real.pi * ℓ * k / n)| := by
    rw [hxl, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
    have h2 : 2 * Real.pi * ℓ * k / n / 2 = Real.pi * ℓ * k / n := by ring
    rw [h2]
  rw [Finset.sum_congr rfl (fun j _ => hpow j), geom_sum_eq hxne, norm_div, hx1, hxl1, div_pow,
    sq_abs, ← div_pow, mul_div_mul_left _ _ two_ne_zero]
