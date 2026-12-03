import OMAStatements.S_mo_204369
import Mathlib

namespace OMA.X_mo_204369

open OMA.S_mo_204369 MeasureTheory

lemma transform (s : ℝ) : gaussianLaplace s = Real.sqrt Real.pi * Real.exp (s ^ 2 / 4) := by
  have he (t : ℝ) : -t ^ 2 - s * t = -(t + s / 2) ^ 2 + s ^ 2 / 4 := by ring
  simp only [gaussianLaplace, he, Real.exp_add, integral_mul_const]
  rw [integral_add_right_eq_self (fun t : ℝ => Real.exp (-t ^ 2)) (s / 2)]
  congr 1
  simpa using integral_gaussian (1 : ℝ)

lemma log_transform : (fun x => Real.log (gaussianLaplace x)) =
    fun x => Real.log (Real.sqrt Real.pi) + x ^ 2 / 4 := by
  funext x
  rw [transform, Real.log_mul (Real.sqrt_pos.2 Real.pi_pos).ne' (Real.exp_ne_zero _), Real.log_exp]

lemma third_deriv :
    deriv (deriv (deriv (fun x => Real.log (gaussianLaplace x)))) = fun _ => 0 := by
  rw [log_transform]
  have h₁ : deriv (fun x : ℝ => Real.log (Real.sqrt Real.pi) + x ^ 2 / 4) = fun x => x / 2 := by
    funext x
    have h := ((hasDerivAt_id x).pow 2).div_const 4
    have hh := ((hasDerivAt_const x (Real.log (Real.sqrt Real.pi))).add h).deriv
    change deriv (fun y : ℝ => Real.log (Real.sqrt Real.pi) + y ^ 2 / 4) x = _ at hh
    rw [hh]
    simp
    ring
  have h₂ : deriv (fun x : ℝ => x / 2) = fun _ => 1 / 2 := by
    funext x
    exact ((hasDerivAt_id x).div_const 2).deriv
  rw [h₁, h₂]
  funext x
  exact (hasDerivAt_const x (1 / 2 : ℝ)).deriv

end OMA.X_mo_204369

open OMA.X_mo_204369

theorem OMA.solution : type_of% @OMA.S_mo_204369.main := by
  refine ⟨transform, fun s => congrFun third_deriv s, ?_⟩
  rw [third_deriv]
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; funext x; exact (hasDerivAt_const x (0 : ℝ)).deriv
