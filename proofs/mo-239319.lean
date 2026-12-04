import OMAStatements.S_mo_239319

open OMA.S_mo_239319

theorem OMA.solution : type_of% @OMA.S_mo_239319.main := by
  intro x y z
  have hg : ∀ x : ℝ, deriv (deriv g) x = (x^2-1)*g x := by
    intro x
    change deriv (deriv (fun y : ℝ => Real.exp (-(y^2/2)))) x = (x^2-1)*Real.exp (-(x^2/2))
    have h := Polynomial.deriv_gaussian_eq_hermite_mul_gaussian 2 x
    simpa [g, Function.iterate_succ_apply', Polynomial.hermite_succ, Polynomial.hermite_zero, pow_two] using h
  simp [F, deriv_mul_const, deriv_const_mul, hg]
  <;> ring