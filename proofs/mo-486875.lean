import OMAStatements.S_mo_486875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486875.main := by
  have key : ∀ u : ℝ → ℝ, Differentiable ℝ u → Differentiable ℝ (deriv u) → ∀ x : ℝ,
      Real.exp (u x) * deriv (deriv (fun t => Real.exp (u t))) x -
          deriv (fun t => Real.exp (u t)) x ^ 2 =
        Real.exp (u x) ^ 2 * deriv (deriv u) x := by
    intro u hu hu' x
    have hd : deriv (fun t => Real.exp (u t)) = fun t => Real.exp (u t) * deriv u t := by
      funext t
      exact ((hu t).hasDerivAt.exp).deriv
    have hd2 : deriv (fun t => Real.exp (u t) * deriv u t) x =
        Real.exp (u x) * deriv u x * deriv u x + Real.exp (u x) * deriv (deriv u) x :=
      (((hu x).hasDerivAt.exp).mul (hu' x).hasDerivAt).deriv
    rw [hd, hd2]
    ring
  refine ⟨key, ?_⟩
  intro c₀ c₁ x
  have hdu : deriv (fun t : ℝ => c₁ * t + c₀) = fun _ => c₁ := by
    funext t
    have h := ((hasDerivAt_id' t).const_mul c₁).add_const c₀
    rw [mul_one] at h
    exact h.deriv
  have h := key (fun t => c₁ * t + c₀) (by fun_prop) (by rw [hdu]; fun_prop) x
  simp only [hdu, deriv_const, mul_zero] at h
  exact h
