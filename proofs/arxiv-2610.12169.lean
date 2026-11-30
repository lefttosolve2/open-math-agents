import OMAStatements.S_arxiv_2610_12169
import Mathlib

/-!
From `U A V = D` (with `D = diag(factors)`) and `A B = d • 1` we get
`D · (V⁻¹ B U⁻¹) = U A V V⁻¹ B U⁻¹ = U (A B) U⁻¹ = d • 1`.
Reading off the `(0, 0)` entry: `factors 0 · X₀₀ = d` with `X = V⁻¹ B U⁻¹` an integer matrix,
so `factors 0 ∣ d`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12169.main := by
  intro r A B U V factors d _ _ _ hUAV hAB
  -- The integer matrix `X = V⁻¹ B U⁻¹` satisfies `D X = d • 1`.
  set X := (V⁻¹ : (Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ˣ).val * B *
    (U⁻¹ : (Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ˣ).val
  have hDX : Matrix.diagonal factors * X = Matrix.diagonal (fun _ => d) := by
    rw [← hUAV]
    have e1 : U.val * A * V.val * X = U.val * (A * B) * (U⁻¹).val := by
      simp only [X, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V.val, Units.mul_inv, Matrix.one_mul]
    rw [e1, hAB]
    have : Matrix.diagonal (fun _ : Fin (r + 1) => d) = d • (1 : Matrix _ _ ℤ) := by
      ext i j; simp [Matrix.diagonal, Matrix.one_apply]
    rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.mul_inv]
  -- Compare the `(0, 0)` entries.
  have h00 := congrFun (congrFun hDX 0) 0
  simp [Matrix.diagonal_mul] at h00
  exact ⟨X 0 0, h00.symm⟩
