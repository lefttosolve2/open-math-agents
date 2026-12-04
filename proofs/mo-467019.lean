import OMAStatements.S_mo_467019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467019.main := by
  have hu : OMA.S_mo_467019.u = fun x => Real.exp (x^2) := rfl
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.exp (x^2)) (2 * x * Real.exp (x^2)) x := by
    intro x
    have h := (hasDerivAt_pow 2 x).exp
    refine h.congr_deriv ?_
    push_cast
    ring
  have hd1 : deriv OMA.S_mo_467019.u = fun x => 2 * x * Real.exp (x^2) := by
    funext x
    rw [hu]
    exact (h1 x).deriv
  have h2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 2 * x * Real.exp (x^2))
      ((2 + 4 * x^2) * Real.exp (x^2)) x := by
    intro x
    have h := ((hasDerivAt_id' x).const_mul (2 : ℝ)).mul (h1 x)
    refine h.congr_deriv ?_
    ring
  have hd2 : ∀ x : ℝ, deriv (deriv OMA.S_mo_467019.u) x = (2 + 4 * x^2) * Real.exp (x^2) := by
    intro x
    rw [hd1]
    exact (h2 x).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact Real.contDiff_exp.comp (contDiff_id.pow 2)
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).neg
  · intro x
    rw [hd2 x, hu]
    ring
  · rintro ⟨c, hc⟩
    have e0 := hc 0
    have e1 := hc 1
    rw [hd2, hu] at e0 e1
    have p0 : (0 : ℝ) < Real.exp ((0:ℝ)^2) := Real.exp_pos _
    have p1 : (0 : ℝ) < Real.exp ((1:ℝ)^2) := Real.exp_pos _
    have c0 : -(2 + 4 * (0:ℝ)^2) = c := by
      apply mul_right_cancel₀ p0.ne'
      linear_combination e0
    have c1 : -(2 + 4 * (1:ℝ)^2) = c := by
      apply mul_right_cancel₀ p1.ne'
      linear_combination e1
    norm_num at c0 c1
    linarith
