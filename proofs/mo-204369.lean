import OMAStatements.S_mo_204369
open OMA.S_mo_204369
namespace OMAAux_S_mo_204369

theorem main_aux :
    (∀ s, gaussianLaplace s = Real.sqrt Real.pi * Real.exp (s^2 / 4)) ∧
    (∀ s, deriv (deriv (deriv (fun x => Real.log (gaussianLaplace x)))) s = 0) ∧
    (∀ n : ℕ, (Nat.iterate deriv n) (deriv (deriv (deriv (fun x => Real.log (gaussianLaplace x))))) = fun _ : ℝ => 0)  := by
  have val : ∀ s, gaussianLaplace s = Real.sqrt Real.pi * Real.exp (s ^ 2 / 4) := by
    intro s
    unfold gaussianLaplace
    have e : ∀ t : ℝ, Real.exp (-t ^ 2 - s * t) = Real.exp (-1 * (t + s / 2) ^ 2) * Real.exp (s ^ 2 / 4) := by
      intro t
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [e]
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_add_right_eq_self (fun t : ℝ => Real.exp (-1 * t ^ 2)) (s / 2),
      integral_gaussian, div_one]
  have lg : (fun x => Real.log (gaussianLaplace x)) = fun x => Real.log (Real.sqrt Real.pi) + x ^ 2 / 4 := by
    funext x
    rw [val, Real.log_mul (Real.sqrt_ne_zero'.mpr Real.pi_pos) (Real.exp_ne_zero _), Real.log_exp]
  have d1 : deriv (fun x : ℝ => Real.log (Real.sqrt Real.pi) + x ^ 2 / 4) = fun x => x / 2 := by
    funext x
    have h : HasDerivAt (fun x : ℝ => Real.log (Real.sqrt Real.pi) + x ^ 2 / 4) (x / 2) x := by
      have := ((hasDerivAt_pow 2 x).div_const 4).const_add (Real.log (Real.sqrt Real.pi))
      refine this.congr_deriv ?_
      simp
      ring
    exact h.deriv
  have d2 : deriv (fun x : ℝ => x / 2) = fun _ => (1 : ℝ) / 2 := by
    funext x
    exact ((hasDerivAt_id x).div_const 2).deriv
  have d3 : deriv (fun _ : ℝ => (1 : ℝ) / 2) = fun _ => (0 : ℝ) := by
    funext x
    exact deriv_const x _
  have all : deriv (deriv (deriv (fun x => Real.log (gaussianLaplace x)))) = fun _ => (0 : ℝ) := by
    rw [lg, d1, d2, d3]
  refine ⟨val, fun s => by rw [all], fun n => ?_⟩
  rw [all]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
      funext x
      exact deriv_const x _
    rw [this, ih]
end OMAAux_S_mo_204369

theorem OMA.solution : type_of% @OMA.S_mo_204369.main := by exact @OMAAux_S_mo_204369.main_aux
