import OMAStatements.S_mo_262560

/-!
Proof of `OMA.S_mo_262560.main`:
Given `A, B : ℂ` with `‖A‖ = 1` and `‖B‖ = 1`, the exponential path
`C t := A * Complex.exp ((t : ℂ) * (Complex.arg (B / A) : ℂ) * Complex.I)`
is continuous on `ℝ`, takes values on the unit circle for all `t : ℝ`, and
satisfies `C 0 = A` and `C 1 = B`.
-/

/-- Solution to `OMA.S_mo_262560.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_262560.main := by
  intro A B hA hB
  let θ : ℝ := Complex.arg (B / A)
  refine ⟨fun t : ℝ => A * Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I), ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const))
  · simp
  · have hA_ne : A ≠ 0 := norm_ne_zero_iff.mp (by rw [hA]; norm_num)
    have hnorm : ‖B / A‖ = 1 := by rw [norm_div, hA, hB, div_one]
    have hpol := Complex.norm_mul_exp_arg_mul_I (B / A)
    rw [hnorm, Complex.ofReal_one, one_mul] at hpol
    simp only [Complex.ofReal_one, one_mul]
    change A * Complex.exp ((θ : ℂ) * Complex.I) = B
    rw [show (θ : ℂ) = (Complex.arg (B / A) : ℂ) from rfl, hpol, mul_div_cancel₀ _ hA_ne]
  · intro t
    rw [norm_mul, hA, one_mul]
    have hexp : (t : ℂ) * (θ : ℂ) * Complex.I = ((t * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp]
    exact Complex.norm_exp_ofReal_mul_I (t * θ)
