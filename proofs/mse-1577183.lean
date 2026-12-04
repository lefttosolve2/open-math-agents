import OMAStatements.S_mse_1577183
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1577183.main := by
  intro d n A hn hA ⟨P, hP, D, hAD⟩
  obtain ⟨u, rfl⟩ := hP
  rw [← Matrix.coe_units_inv] at hAD
  subst hAD
  rw [Units.conj_pow] at hA
  have hD : Matrix.diagonal D ^ n = 1 := by
    have h2 := congrArg (fun M => ((u⁻¹ : (Matrix (Fin d) (Fin d) ℝ)ˣ) : Matrix (Fin d) (Fin d) ℝ) * M * (u : Matrix (Fin d) (Fin d) ℝ)) hA
    simpa [mul_assoc] using h2
  rw [Matrix.diagonal_pow, ← Matrix.diagonal_one] at hD
  have h1 : D = fun _ => 1 := by
    funext i
    have := congrFun (Matrix.diagonal_injective hD) i
    exact hn.pow_injective (by simpa using this)
  rw [h1, Matrix.diagonal_one, mul_one, Units.mul_inv]
