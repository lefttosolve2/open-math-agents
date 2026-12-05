import OMAStatements.S_mo_239319

namespace OMA.P_mo_239319
open OMA.S_mo_239319

theorem solution : ∀ x y z : ℝ,
    deriv (deriv (fun t => F t y z)) x +
    deriv (deriv (fun t => F x t z)) y +
    deriv (deriv (fun t => F x y t)) z - (x^2+y^2+z^2)*F x y z =
      -3*F x y z := by
  have hgd : ∀ t : ℝ, HasDerivAt g (-t * g t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t :=
      (((hasDerivAt_pow 2 t).div_const 2).neg).congr_deriv (by norm_num)
    exact h1.exp.congr_deriv (by dsimp only [g]; ring)
  have hg1 : deriv g = fun t => -t * g t := by
    ext t; exact (hgd t).deriv
  have hg2 : ∀ t : ℝ, deriv (deriv g) t = (t ^ 2 - 1) * g t := by
    intro t
    rw [hg1]
    have hd := ((hasDerivAt_id t).neg).mul (hgd t)
    exact (hd.congr_deriv (by dsimp only [Pi.neg_apply, id_eq]; ring)).deriv
  have hcmul : ∀ (c u : ℝ), deriv (deriv (fun t => c * g t)) u = c * deriv (deriv g) u := by
    intro c u
    have h1 : deriv (fun t => c * g t) = fun t => c * deriv g t := by
      ext t; exact deriv_const_mul c (hgd t).differentiableAt
    rw [h1]
    exact deriv_const_mul c (by
      rw [hg1]
      exact (((hasDerivAt_id u).neg).mul (hgd u)).differentiableAt)
  intro x y z
  have hx : (fun t => F t y z) = fun t => (g y * g z) * g t := by ext t; dsimp only [F]; ring
  have hy : (fun t => F x t z) = fun t => (g x * g z) * g t := by ext t; dsimp only [F]; ring
  have hz : (fun t => F x y t) = fun t => (g x * g y) * g t := by ext t; dsimp only [F]
  rw [hx, hy, hz, hcmul, hcmul, hcmul, hg2 x, hg2 y, hg2 z]
  dsimp only [F]
  ring

end OMA.P_mo_239319

theorem OMA.solution : type_of% @OMA.S_mo_239319.main := OMA.P_mo_239319.solution
