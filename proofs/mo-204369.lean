import OMAStatements.S_mo_204369

namespace OMA.P_mo_204369
open OMA.S_mo_204369

theorem solution :
    (∀ s, gaussianLaplace s = Real.sqrt Real.pi * Real.exp (s^2 / 4)) ∧
    (∀ s, deriv (deriv (deriv (fun x => Real.log (gaussianLaplace x)))) s = 0) ∧
    (∀ n : ℕ, (Nat.iterate deriv n) (deriv (deriv (deriv (fun x => Real.log (gaussianLaplace x))))) = fun _ : ℝ => 0) := by
  have hL : ∀ s : ℝ, gaussianLaplace s = Real.sqrt Real.pi * Real.exp (s ^ 2 / 4) := by
    intro s
    dsimp only [gaussianLaplace]
    have hrew : (fun t : ℝ => Real.exp (-t ^ 2 - s * t)) =
        fun t : ℝ => Real.exp (s ^ 2 / 4) * Real.exp (-(1 : ℝ) * (t + s / 2) ^ 2) := by
      ext t
      rw [← Real.exp_add]
      congr 1; ring
    rw [hrew, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add_right_eq_self (fun t : ℝ => Real.exp (-(1 : ℝ) * t ^ 2)) (s / 2),
        integral_gaussian (1 : ℝ)]
    rw [div_one, mul_comm]
  have hlog : (fun x : ℝ => Real.log (gaussianLaplace x)) =
      fun x : ℝ => Real.log (Real.sqrt Real.pi) + x ^ 2 / 4 := by
    ext x
    rw [hL x, Real.log_mul (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp]
  have hd1 : deriv (fun x : ℝ => Real.log (gaussianLaplace x)) = fun x : ℝ => x / 2 := by
    rw [hlog]; ext x
    have hd := (hasDerivAt_const x (Real.log (Real.sqrt Real.pi))).add
      ((hasDerivAt_pow 2 x).div_const 4)
    exact (hd.congr_deriv (by norm_num; ring)).deriv
  have hd2 : deriv (deriv (fun x : ℝ => Real.log (gaussianLaplace x))) = fun _ : ℝ => (1 / 2 : ℝ) := by
    rw [hd1]; ext x
    exact (((hasDerivAt_id x).div_const 2).congr_deriv (by norm_num)).deriv
  have hd3 : deriv (deriv (deriv (fun x : ℝ => Real.log (gaussianLaplace x)))) = fun _ : ℝ => (0 : ℝ) := by
    rw [hd2]; ext x
    exact deriv_const x (1 / 2 : ℝ)
  refine ⟨hL, fun s => by rw [hd3], fun n => ?_⟩
  rw [hd3]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext x
    exact deriv_const x (0 : ℝ)

end OMA.P_mo_204369

theorem OMA.solution : type_of% @OMA.S_mo_204369.main := OMA.P_mo_204369.solution
