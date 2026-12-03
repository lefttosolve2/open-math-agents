import OMAStatements.S_mo_204369
import Mathlib

theorem OMA.gl_eq_204369 (s : ℝ) :
    OMA.S_mo_204369.gaussianLaplace s = Real.sqrt Real.pi * Real.exp (s ^ 2 / 4) := by
  unfold OMA.S_mo_204369.gaussianLaplace
  have h1 : (fun t : ℝ => Real.exp (-t ^ 2 - s * t)) =
      fun t => Real.exp (-1 * (t + s / 2) ^ 2) * Real.exp (s ^ 2 / 4) := by
    funext t
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1, MeasureTheory.integral_mul_const,
    MeasureTheory.integral_add_right_eq_self (fun t : ℝ => Real.exp (-1 * t ^ 2)) (s / 2),
    integral_gaussian, div_one]

theorem OMA.log_eq_204369 :
    (fun x => Real.log (OMA.S_mo_204369.gaussianLaplace x)) =
      fun x => Real.log (Real.sqrt Real.pi) + x ^ 2 / 4 := by
  funext x
  rw [OMA.gl_eq_204369, Real.log_mul (by positivity) (by positivity), Real.log_exp]

theorem OMA.d3_204369 :
    deriv (deriv (deriv (fun x => Real.log (OMA.S_mo_204369.gaussianLaplace x)))) =
      fun _ : ℝ => 0 := by
  rw [OMA.log_eq_204369]
  have e1 : deriv (fun x : ℝ => Real.log (Real.sqrt Real.pi) + x ^ 2 / 4) = fun x => x / 2 := by
    funext x
    have : HasDerivAt (fun x : ℝ => Real.log (Real.sqrt Real.pi) + x ^ 2 / 4) (x / 2) x := by
      have h := ((hasDerivAt_pow 2 x).div_const 4).const_add (Real.log (Real.sqrt Real.pi))
      have e : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 4 = x / 2 := by
        rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring
      rw [e] at h
      exact h
    exact this.deriv
  have e2 : deriv (fun x : ℝ => x / 2) = fun _ => 1 / 2 := by
    funext x
    exact ((hasDerivAt_id x).div_const 2).deriv
  rw [e1, e2]
  funext x
  exact deriv_const x _

theorem OMA.solution : type_of% @OMA.S_mo_204369.main := by
  refine ⟨OMA.gl_eq_204369, fun s => by rw [OMA.d3_204369], ?_⟩
  intro n
  rw [OMA.d3_204369]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    exact deriv_const x _

