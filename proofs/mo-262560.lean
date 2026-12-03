import OMAStatements.S_mo_262560

namespace OMA.P_mo_262560
open OMA.S_mo_262560

theorem solution : ∀ A B : ℂ, ‖A‖ = 1 → ‖B‖ = 1 → ∃ C : ℝ → ℂ,
    Continuous C ∧ C 0 = A ∧ C 1 = B ∧ ∀ t : ℝ, ‖C t‖ = 1 := by
  intro A B hA hB
  let θ : ℝ := Complex.arg (B * A⁻¹)
  refine ⟨fun t : ℝ => A * Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)), ?_, ?_, ?_, ?_⟩
  · fun_prop
  · simp
  · have hA0 : A ≠ 0 := by intro h; simp [h] at hA
    have hnorm : ‖B * A⁻¹‖ = 1 := by rw [norm_mul, norm_inv, hB, hA]; norm_num
    have hexp : Complex.exp (Complex.I * (θ : ℂ)) = B * A⁻¹ := by
      have hpolar := Complex.norm_mul_exp_arg_mul_I (B * A⁻¹)
      rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at hpolar
      exact hpolar
    simp only [one_mul]
    rw [hexp]
    field_simp [hA0]
  · intro t
    rw [norm_mul, hA, one_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]

end OMA.P_mo_262560

theorem OMA.solution : type_of% @OMA.S_mo_262560.main := OMA.P_mo_262560.solution
