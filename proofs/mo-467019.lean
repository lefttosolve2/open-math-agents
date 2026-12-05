import OMAStatements.S_mo_467019
import Mathlib

open OMA.S_mo_467019

theorem OMA.solution : type_of% @OMA.S_mo_467019.main := by
  have h1 : ∀ x : ℝ, deriv u x = 2*x*u x := by
    intro x
    have h := ((hasDerivAt_id x).pow 2).exp
    have h' : HasDerivAt u (2*x*u x) x := by
      change HasDerivAt (fun y : ℝ => Real.exp (y^2)) (2*x*Real.exp (x^2)) x
      simpa [Pi.pow_apply, Nat.reduceSub, mul_comm, mul_left_comm, mul_assoc] using h
    exact h'.deriv
  have h2 : ∀ x : ℝ, deriv (deriv u) x = (2+4*x^2)*u x := by
    intro x
    rw [show deriv u = (fun y => 2*y*u y) from funext h1]
    have hu : HasDerivAt u (2*x*u x) x := by
      have h := ((hasDerivAt_id x).pow 2).exp
      change HasDerivAt (fun y : ℝ => Real.exp (y^2)) (2*x*Real.exp (x^2)) x
      simpa [Pi.pow_apply, Nat.reduceSub, mul_comm, mul_left_comm, mul_assoc] using h
    have h : HasDerivAt (fun y : ℝ => 2*y*u y) (2*u x + (2*x)*(2*x*u x)) x := by
      simpa [Pi.mul_def] using ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id x)).mul hu
    have h' : HasDerivAt (fun y : ℝ => 2*y*u y) ((2+4*x^2)*u x) x := by
      convert h using 1 <;> ring
    exact h'.deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold u
    fun_prop
  · fun_prop
  · intro x
    rw [h2]
    ring
  · rintro ⟨c, hc⟩
    have ha := hc 0
    have hb := hc 1
    rw [h2] at ha hb
    norm_num [u] at ha hb
    have hp := Real.exp_pos 1
    nlinarith