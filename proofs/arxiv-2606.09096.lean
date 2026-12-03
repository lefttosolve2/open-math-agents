import OMAStatements.S_arxiv_2606_09096

open OMA.S_arxiv_2606_09096

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09096.main := by
  intro a n z ha
  let p : ℂ := z + (Real.pi : ℂ) * n / a
  have he (x : ℝ) : intervalMode a n x * Complex.exp (Complex.I * z * x) =
      Complex.exp ((Complex.I * p) * x) := by
    rw [intervalMode, ← Complex.exp_add]
    congr 1
    dsimp [p]
    ring
  simp only [he]
  change _ = if p = 0 then 2 * (a : ℂ) else
    2 * Complex.sin ((a : ℂ) * z + n * (Real.pi : ℂ)) / p
  by_cases hp : p = 0
  · simp [hp, intervalIntegral.integral_const, Algebra.smul_def, two_mul, sub_neg_eq_add]
  · rw [if_neg hp, integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero hp)]
    have hpa : p * (a : ℂ) = (a : ℂ) * z + n * (Real.pi : ℂ) := by
      dsimp [p]
      have hcast : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      field_simp
    rw [← hpa, Complex.sin]
    push_cast
    rw [show Complex.I * p * (a : ℂ) = p * (a : ℂ) * Complex.I by ring,
      show Complex.I * p * (-(a : ℂ)) = -(p * (a : ℂ) * Complex.I) by ring]
    field_simp [Complex.I_ne_zero]
    simp only [Complex.I_sq]
    ring
