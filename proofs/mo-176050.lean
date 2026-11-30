import OMAStatements.S_mo_176050
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

-- Problem: a product of Dirichlet eigenfunctions on (0,1) is not an eigenfunction
-- (MathOverflow 176050)
-- Credit: @yhay81
-- u = v = sin(pi x) has u'' = -pi^2 u, but (u^2)'' = 2 pi^2 (cos^2 - sin^2)(pi x) is -2 pi^2 at
-- x = 1/2 (where u^2 = 1) and 0 at x = 1/4 (where u^2 = 1/2), so no mu works.

namespace OMA.P176050

open OMA.S_mo_176050 Real

theorem hs (x : ℝ) : HasDerivAt (fun x => sin (π * x)) (π * cos (π * x)) x := by
  have := ((hasDerivAt_id' x).const_mul π).sin
  simp only [mul_one] at this
  convert this using 1; ring

theorem hc (x : ℝ) : HasDerivAt (fun x => cos (π * x)) (-(π * sin (π * x))) x := by
  have := ((hasDerivAt_id' x).const_mul π).cos
  simp only [mul_one] at this
  convert this using 1; ring

theorem d1 : deriv (fun x => sin (π * x)) = fun x => π * cos (π * x) := by
  funext x; exact (hs x).deriv

theorem d2 : deriv (deriv (fun x => sin (π * x))) = fun x => -π ^ 2 * sin (π * x) := by
  rw [d1]; funext x
  have := ((hc x).const_mul π).deriv
  rw [this]; ring

theorem e1 : deriv (fun x => sin (π * x) * sin (π * x)) =
    fun x => 2 * π * (sin (π * x) * cos (π * x)) := by
  funext x
  have h : HasDerivAt (fun x => sin (π * x) * sin (π * x))
      (π * cos (π * x) * sin (π * x) + sin (π * x) * (π * cos (π * x))) x := (hs x).mul (hs x)
  rw [h.deriv]; ring

theorem e2 : deriv (deriv (fun x => sin (π * x) * sin (π * x))) =
    fun x => 2 * π ^ 2 * (cos (π * x) ^ 2 - sin (π * x) ^ 2) := by
  rw [e1]; funext x
  have h : HasDerivAt (fun x => 2 * π * (sin (π * x) * cos (π * x)))
      (2 * π * (π * cos (π * x) * cos (π * x) + sin (π * x) * (-(π * sin (π * x))))) x :=
    ((hs x).mul (hc x)).const_mul (2 * π)
  rw [h.deriv]; ring

theorem eig : IsDirichletEigenfunction (fun x => sin (π * x)) := by
  refine ⟨by fun_prop, by simp, by simp, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩,
    ⟨-π ^ 2, fun x _ => by rw [d2]⟩⟩
  show sin (π * (1 / 2)) ≠ 0
  rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two]; norm_num

end OMA.P176050

open OMA.S_mo_176050 OMA.P176050 Real in
theorem OMA.solution : type_of% @OMA.S_mo_176050.main := by
  refine ⟨_, _, eig, eig, ?_⟩
  rintro ⟨-, -, -, -, μ, hμ⟩
  have h1 := hμ (1 / 2) ⟨by norm_num, by norm_num⟩
  have h2 := hμ (1 / 4) ⟨by norm_num, by norm_num⟩
  rw [e2] at h1 h2
  simp only at h1 h2
  rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two] at h1
  rw [show π * (1 / 4) = π / 4 by ring, Real.sin_pi_div_four, Real.cos_pi_div_four] at h2
  have hsq : (√2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq' : √2 / 2 * (√2 / 2) = (1 / 2 : ℝ) := by rw [← sq]; exact hsq
  rw [hsq, hsq'] at h2
  have hμ0 : μ = 0 := by linarith
  rw [hμ0] at h1
  have := Real.pi_pos
  nlinarith
