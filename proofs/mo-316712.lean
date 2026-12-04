import OMAStatements.S_mo_316712

open OMA.S_mo_316712

theorem OMA.solution : type_of% @OMA.S_mo_316712.main := by
  intro R l θ
  dsimp only
  have hInt :
      (∫ y in (0 : ℝ)..1, Real.exp (2 * R * y) *
        (R * (1 + l * y)^2 + l * (1 + l * y))) =
      (Real.exp (2 * R) * (1 + l)^2 - 1) / 2 := by
    let F (y : ℝ) := Real.exp (2 * R * y) * (1 + l * y)^2 / 2
    have hF (y : ℝ) : HasDerivAt F
        (Real.exp (2 * R * y) * (R * (1 + l * y)^2 + l * (1 + l * y))) y := by
      have h₁ : HasDerivAt (fun t : ℝ => Real.exp (2 * R * t))
          (Real.exp (2 * R * y) * (2 * R)) y := by
        simpa using ((hasDerivAt_id y).const_mul (2 * R)).exp
      have h₂ : HasDerivAt (fun t : ℝ => 1 + l * t) l y := by
        simpa using ((hasDerivAt_id y).const_mul l).const_add 1
      unfold F
      convert (h₁.mul (h₂.pow 2)).div_const (2 : ℝ) using 1 <;> first | rfl | (simp only [Pi.pow_apply] <;> ring)
    have hc : Continuous (fun y : ℝ => Real.exp (2 * R * y) *
        (R * (1 + l * y)^2 + l * (1 + l * y))) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hF y) (hc.intervalIntegrable 0 1)]
    simp [F]
    ring
  rw [hInt]
  constructor
  · ring
  · have hzero : (Real.exp (2 * R) * (1 + l)^2 - 1) / 2 = 0 ↔
        Real.exp (2 * R) * (1 + l)^2 = 1 := by
      constructor <;> intro h <;> linarith
    rw [mul_eq_zero, hzero]
