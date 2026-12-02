import OMAStatements.S_mo_277864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_277864.main := by
  intro n k ℓ hk hkn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans hk hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_lt_n : (k : ℝ) < n := Nat.cast_lt.mpr hkn
  set θ : ℝ := Real.pi * k / n
  have hθ_pos : 0 < θ := div_pos (mul_pos Real.pi_pos hk_pos) hn_pos
  have hθ_lt : θ < Real.pi := by
    dsimp only [θ]
    rw [div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hnorm_sub : ∀ φ : ℝ,
      ‖Complex.exp ((2 * φ : ℝ) * Complex.I) - 1‖ = 2 * |Real.sin φ| := fun φ => by
    have hfac : Complex.exp ((2 * φ : ℝ) * Complex.I) - 1 =
        Complex.exp ((φ : ℂ) * Complex.I) * (2 * Complex.I * Complex.sin (φ : ℂ)) := by
      rw [Complex.sin]
      have h1 : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) =
          Complex.exp ((2 * φ : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (-(φ : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add, show (φ : ℂ) * Complex.I + -(φ : ℂ) * Complex.I = 0 by ring,
          Complex.exp_zero]
      have h3 : 2 * Complex.I * ((Complex.exp (-(φ : ℂ) * Complex.I) -
          Complex.exp ((φ : ℂ) * Complex.I)) * Complex.I / 2) =
          Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp (-(φ : ℂ) * Complex.I) := by
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [h3, mul_sub, h1, h2]
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_sin,
      norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs]
  set r : ℂ := Complex.exp ((2 * θ : ℝ) * Complex.I)
  have hr_ne : r ≠ 1 := by
    intro h1
    have h0 : ‖r - 1‖ = 0 := by rw [h1, sub_self, norm_zero]
    rw [hnorm_sub θ] at h0
    have : Real.sin θ = 0 := abs_eq_zero.mp (by linarith)
    linarith
  have hterm : ∀ j : ℕ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) ^ (j * k) = r ^ j := fun j => by
    dsimp only [r, θ]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [geom_sum_eq hr_ne]
  have hpow : r ^ ℓ = Complex.exp ((2 * ((ℓ : ℝ) * θ) : ℝ) * Complex.I) := by
    dsimp only [r]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow, norm_div, hnorm_sub ((ℓ : ℝ) * θ), hnorm_sub θ]
  have harg : (ℓ : ℝ) * θ = Real.pi * ℓ * k / n := by dsimp only [θ]; ring
  rw [harg, mul_div_mul_left _ _ (two_ne_zero), div_pow, sq_abs, sq_abs, ← div_pow]
