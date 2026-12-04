import OMAStatements.S_mo_204369

open MeasureTheory OMA.S_mo_204369

theorem OMA.solution : type_of% @OMA.S_mo_204369.main := by
  have transform (s : ℝ) : gaussianLaplace s = Real.sqrt Real.pi * Real.exp (s ^ 2 / 4) := by
    have completeSquare (t : ℝ) : -t ^ 2 - s * t = -((t + s / 2) ^ 2) + s ^ 2 / 4 := by
      ring
    unfold gaussianLaplace
    simp_rw [completeSquare, Real.exp_add]
    rw [integral_mul_const,
      integral_add_right_eq_self (fun t : ℝ => Real.exp (-(t ^ 2))) (s / 2)]
    rw [show (∫ t : ℝ, Real.exp (-(t ^ 2))) = Real.sqrt Real.pi by
      simpa only [neg_mul, one_mul, div_one] using integral_gaussian (1 : ℝ)]
  have logTransform :
      (fun s => Real.log (gaussianLaplace s)) = fun s => Real.log (Real.sqrt Real.pi) + s ^ 2 / 4 := by
    funext s
    rw [transform s, Real.log_mul (Real.sqrt_pos.2 Real.pi_pos).ne'
      (Real.exp_pos _).ne', Real.log_exp]
  have firstDerivative :
      deriv (fun s => Real.log (gaussianLaplace s)) = fun s => s / 2 := by
    rw [logTransform]
    apply deriv_eq
    intro s
    convert (((hasDerivAt_id' s).fun_pow 2).div_const 4).const_add
      (Real.log (Real.sqrt Real.pi)) using 1
    norm_num
    ring
  have secondDerivative : deriv (fun s : ℝ => s / 2) = fun _ => 1 / 2 :=
    deriv_eq fun s => (hasDerivAt_id' s).div_const 2
  have thirdDerivative :
      deriv (deriv (deriv (fun s => Real.log (gaussianLaplace s)))) = fun _ => 0 := by
    rw [firstDerivative, secondDerivative, deriv_const']
  refine ⟨transform, fun s => congrFun thirdDerivative s, ?_⟩
  intro n
  rw [thirdDerivative]
  exact Function.iterate_fixed (deriv_const' (𝕜 := ℝ) (0 : ℝ)) n
