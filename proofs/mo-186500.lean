import OMAStatements.S_mo_186500

open OMA.S_mo_186500

/-!
# Proof for MathOverflow 186500

Proves `main`: verifies directly that `A = !![1, 0; 0, 2]` and
`B = !![1, 1; 1, 1]` are symmetric (`Aᵀ = A`, `Bᵀ = B`), `det A = 2`, `det B = 0`, `B ≠ 0`, and
`A * B ≠ B * A`.
-/

/-- Proves `main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_186500.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  · simp [A, Matrix.det_fin_two]
  · simp [B, Matrix.det_fin_two]
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [B] at h00
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
