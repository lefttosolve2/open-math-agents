import OMAStatements.S_mo_80562

open OMA.S_mo_80562
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_80562.main := by
  rintro ⟨η, hη⟩
  let B : ℝ := η.real Set.univ
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  let A : ℝ := Real.exp (B + 1)
  have hA : 0 < A := Real.exp_pos _
  have hA2 : 2 ≤ A := by
    have h := Real.add_one_le_exp (B + 1)
    dsimp [A]
    linarith
  let x : ℝ := 1 / A
  have hx : 0 < x := div_pos (by norm_num) hA
  have hhalf : x ≤ 1 / 2 := by
    dsimp [x]
    apply (div_le_iff₀ hA).2
    linarith
  have hinv : 1 / x = A := by simp [x, one_div]
  have hlog : Real.log (1 / |x|) = B + 1 := by
    rw [abs_of_pos hx, hinv]
    exact Real.log_exp _
  have hnorm (t : ℝ) : ‖Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  have hbound :
      ‖∫ t : ℝ, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) ∂η‖ ≤ B := by
    calc
      _ ≤ ∫ t : ℝ, ‖Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))‖ ∂η :=
        norm_integral_le_integral_norm _
      _ = B := by simp only [hnorm, integral_const, smul_eq_mul, mul_one, B]
  rw [hη x hx hhalf, hlog, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ B + 1)] at hbound
  linarith
