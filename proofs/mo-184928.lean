import OMAStatements.S_mo_184928
open MvPolynomial OMA.S_mo_184928
private noncomputable def p : MvPolynomial (Fin 2) ℝ := X 0 ^ 3 * X 1 - X 0 * X 1 ^ 3
private theorem p_eval (a b : ℝ) : eval ![a, b] p = a ^ 3 * b - a * b ^ 3 := by
  simp [p]
theorem OMA.solution : type_of% @OMA.S_mo_184928.main := by
  intro h
  have hne : p ≠ 0 := by
    intro h0
    have := p_eval 1 2
    rw [h0, map_zero] at this
    norm_num at this
  have hrot : RotInvariant 4 p := by
    intro x y
    have hθ : 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
    rw [hθ, Real.cos_pi_div_two, Real.sin_pi_div_two, p_eval, p_eval]
    ring
  have hodd : OddInY p := by
    intro x y
    rw [p_eval, p_eval]
    ring
  grind
