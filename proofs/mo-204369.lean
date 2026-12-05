import OMAStatements.S_mo_204369

/-!
Proof of `OMA.S_mo_204369.main`:
1. Completing the square `-t^2 - s*t = -(t + s/2)^2 + s^2/4` pulls `exp (s^2 / 4)` out
   of the integral, and translation invariance reduces the remaining integral to `∫ t, exp (-t^2) = √π`.
2. Taking the logarithm yields `log √π + x^2 / 4`, whose first three derivatives are
   `x / 2`, `1 / 2`, and `0` identically on `ℝ`.
3. Iterating `deriv` any `n` times on the constant zero function stays identically zero.
-/

namespace OMA.Proof_mo_204369

open OMA.S_mo_204369 MeasureTheory

private theorem gaussianLaplace_eq (s : ℝ) :
    gaussianLaplace s = Real.sqrt Real.pi * Real.exp (s ^ 2 / 4) := by
  have hsq : (fun t : ℝ => Real.exp (-t ^ 2 - s * t)) =
      fun t : ℝ => Real.exp (s ^ 2 / 4) * Real.exp (-(t + s / 2) ^ 2) := by
    ext t
    rw [← Real.exp_add]
    congr 1
    ring
  rw [gaussianLaplace, hsq, integral_const_mul,
    MeasureTheory.integral_add_right_eq_self (fun t : ℝ => Real.exp (-t ^ 2)) (s / 2)]
  have hg : (∫ t : ℝ, Real.exp (-t ^ 2)) = Real.sqrt Real.pi := by
    simpa [one_mul, div_one] using integral_gaussian (1 : ℝ)
  rw [hg, mul_comm]

private theorem log_gaussianLaplace :
    (fun x : ℝ => Real.log (gaussianLaplace x)) =
      fun x : ℝ => Real.log (Real.sqrt Real.pi) + x ^ 2 / 4 := by
  ext x
  rw [gaussianLaplace_eq,
    Real.log_mul (Real.sqrt_pos.mpr Real.pi_pos).ne' (Real.exp_ne_zero _),
    Real.log_exp]

private theorem deriv3_log_gaussianLaplace :
    deriv (deriv (deriv (fun x : ℝ => Real.log (gaussianLaplace x)))) = fun _ : ℝ => 0 := by
  have hd1 : deriv (fun x : ℝ => Real.log (gaussianLaplace x)) = fun x : ℝ => x / 2 := by
    ext x
    rw [log_gaussianLaplace]
    have h := (hasDerivAt_const x (Real.log (Real.sqrt Real.pi))).add
      ((hasDerivAt_pow 2 x).div_const 4)
    have hd : deriv (fun x : ℝ => Real.log (Real.sqrt Real.pi) + x ^ 2 / 4) x =
        0 + ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 4 := h.deriv
    rw [hd]
    norm_num
    ring
  have hd2 : deriv (deriv (fun x : ℝ => Real.log (gaussianLaplace x))) = fun _ : ℝ => 1 / 2 := by
    ext x
    rw [hd1]
    have h : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const 2
    exact h.deriv
  ext s
  rw [hd2, deriv_const']

theorem main :
    (∀ s, gaussianLaplace s = Real.sqrt Real.pi * Real.exp (s ^ 2 / 4)) ∧
    (∀ s, deriv (deriv (deriv (fun x => Real.log (gaussianLaplace x)))) s = 0) ∧
    (∀ n : ℕ, (Nat.iterate deriv n)
      (deriv (deriv (deriv (fun x => Real.log (gaussianLaplace x))))) = fun _ : ℝ => 0) := by
  refine ⟨gaussianLaplace_eq, ?_, ?_⟩
  · intro s
    rw [deriv3_log_gaussianLaplace]
  · intro n
    rw [deriv3_log_gaussianLaplace]
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext s
      simp

end OMA.Proof_mo_204369

theorem OMA.solution : type_of% @OMA.S_mo_204369.main := OMA.Proof_mo_204369.main
