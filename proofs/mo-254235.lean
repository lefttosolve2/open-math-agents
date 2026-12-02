import OMAStatements.S_mo_254235
import Mathlib

namespace OMA.S_mo_254235

private noncomputable def X_sol (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, Real.sin t; Real.sin t, -Real.cos t]

private noncomputable def Y_sol (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-Real.sin t, Real.cos t; Real.cos t, Real.sin t]

private lemma X_sol_sq (t : ℝ) : X_sol t ^ 2 = 1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X_sol, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

private lemma X_sol_cube (t : ℝ) : X_sol t ^ 3 = X_sol t := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, X_sol_sq, one_mul]

private theorem sol_main : type_of% @OMA.S_mo_254235.main := by
  refine ⟨X_sol, Y_sol, 2 * Real.pi, Real.two_pi_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X_sol, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y_sol, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · refine ⟨0, Real.pi, ?_⟩
    intro h
    have h00 := congr_fun (congr_fun (congr_arg Prod.fst h) 0) 0
    simp [X_sol] at h00
    norm_num at h00
  · intro t i j
    rw [X_sol_cube, sub_self, sub_zero]
    fin_cases i <;> fin_cases j
    · refine ⟨by simpa [X_sol, Y_sol] using Real.hasDerivAt_cos t,
              by simpa [X_sol, Y_sol] using (Real.hasDerivAt_sin t).fun_neg⟩
    · refine ⟨by simpa [X_sol, Y_sol] using Real.hasDerivAt_sin t,
              by simpa [X_sol, Y_sol] using Real.hasDerivAt_cos t⟩
    · refine ⟨by simpa [X_sol, Y_sol] using Real.hasDerivAt_sin t,
              by simpa [X_sol, Y_sol] using Real.hasDerivAt_cos t⟩
    · refine ⟨by simpa [X_sol, Y_sol] using (Real.hasDerivAt_cos t).fun_neg,
              by simpa [X_sol, Y_sol] using Real.hasDerivAt_sin t⟩
  · intro t ⟨hX, hY⟩
    have h1 : Real.sin t = 0 := by
      simpa [X_sol] using hX (show (0 : Fin 2) ≠ 1 by decide)
    have h2 : Real.cos t = 0 := by
      simpa [Y_sol] using hY (show (0 : Fin 2) ≠ 1 by decide)
    have h3 := Real.sin_sq_add_cos_sq t
    rw [h1, h2] at h3
    norm_num at h3

end OMA.S_mo_254235

theorem OMA.solution : type_of% @OMA.S_mo_254235.main := OMA.S_mo_254235.sol_main
