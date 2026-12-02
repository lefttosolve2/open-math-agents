import OMAStatements.S_mo_330294
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330294.main := by
  refine ⟨fun ε hε => ?_, ?_⟩
  · have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    refine ⟨!![(ε : ℂ) / 2, 0; 0, 1], ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      simp [hε']
    · have hinv : (!![(ε : ℂ) / 2, 0; 0, 1])⁻¹ = !![2 / (ε : ℂ), 0; 0, 1] := by
        apply Matrix.inv_eq_left_inv
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        exact hε.ne'
      rw [hinv]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_330294.B, hε]
      · rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero two_ne_zero hε')]
        simp [hε]
      · rw [abs_of_pos hε]; linarith
  · rintro ⟨A, hA, h⟩
    have h1 : A * OMA.S_mo_330294.B = A := by
      have := congrArg (· * A) h
      simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA] using this
    have h2 : OMA.S_mo_330294.B = 1 := by
      have := congrArg (A⁻¹ * ·) h1
      simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA] using this
    have := congrFun (congrFun h2 0) 1
    simp [OMA.S_mo_330294.B] at this
