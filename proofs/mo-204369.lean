import OMAStatements.S_mo_204369
import Mathlib

lemma OMA.gl_eq (s : ℝ) :
    OMA.S_mo_204369.gaussianLaplace s = Real.sqrt Real.pi * Real.exp (s^2/4) := by
  unfold OMA.S_mo_204369.gaussianLaplace
  have h1 : (fun t : ℝ => Real.exp (-t^2 - s*t)) =
      fun t : ℝ => Real.exp (s^2/4) * Real.exp (-1 * (t + s/2)^2) := by
    funext t
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : ∫ t : ℝ, Real.exp (-1 * (t + s/2)^2) = ∫ t : ℝ, Real.exp (-1 * t^2) :=
    MeasureTheory.integral_add_right_eq_self (fun u : ℝ => Real.exp (-1 * u^2)) (s/2)
  have h2 : ∫ t : ℝ, Real.exp (-1 * t^2) = Real.sqrt Real.pi := by
    have h := integral_gaussian 1
    rw [div_one] at h
    exact h
  rw [h1, MeasureTheory.integral_const_mul, h3, h2]
  ring

lemma OMA.iter_zero (n : ℕ) : deriv^[n] (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    simp

lemma OMA.d3 :
    deriv (deriv (deriv (fun x => Real.log (OMA.S_mo_204369.gaussianLaplace x)))) =
      fun _ => 0 := by
  have hG : (fun x => Real.log (OMA.S_mo_204369.gaussianLaplace x)) =
      fun x => Real.log (Real.sqrt Real.pi) + x^2/4 := by
    funext x
    rw [OMA.gl_eq, Real.log_mul (Real.sqrt_ne_zero'.mpr Real.pi_pos) (Real.exp_ne_zero _),
      Real.log_exp]
  have h1 : deriv (fun x : ℝ => Real.log (Real.sqrt Real.pi) + x^2/4) = fun x => x/2 := by
    funext x
    have h : HasDerivAt (fun x : ℝ => Real.log (Real.sqrt Real.pi) + x^2/4) (x/2) x := by
      have h0 := ((hasDerivAt_pow 2 x).div_const 4).const_add (Real.log (Real.sqrt Real.pi))
      refine h0.congr_deriv ?_
      norm_num
      ring
    exact h.deriv
  have h2 : deriv (fun x : ℝ => x/2) = fun _ => 1/2 := by
    funext x
    exact ((hasDerivAt_id x).div_const 2).deriv
  have h3 : deriv (fun _ : ℝ => (1/2 : ℝ)) = fun _ => 0 := by
    funext x
    simp
  rw [hG, h1, h2, h3]

theorem OMA.solution : type_of% @OMA.S_mo_204369.main := by
  refine ⟨OMA.gl_eq, fun s => ?_, fun n => ?_⟩
  · rw [OMA.d3]
  · rw [OMA.d3]
    exact OMA.iter_zero n
