import OMAStatements.S_mo_357497

open OMA.S_mo_357497

theorem OMA.solution : type_of% @OMA.S_mo_357497.main := by
  intro n v h k hk hkn
  let A := colMat (v (k - 1)) (v k)
  let B := colMat (v k) (v (k + 1))
  let C := A⁻¹ * B
  change ∃ m : ℤ, C = !![0, 1; 1, m]
  have hA : A.det = (-1 : ℤ) ^ k := h k hk (by omega)
  have hB : B.det = (-1 : ℤ) ^ (k + 1) := by
    simpa [B] using h (k + 1) (by omega) hkn
  have hu : IsUnit A.det := by
    rw [hA]
    exact (show IsUnit (-1 : ℤ) by simp).pow k
  have hright : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
  have hleft : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
  have hAC : A * C = B := by
    simp [C, ← Matrix.mul_assoc, hright]
  have hdet : C.det = -1 := by
    have hh := congrArg Matrix.det hAC
    rw [Matrix.det_mul, hA, hB, pow_succ] at hh
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hh
  have hcol (i : Fin 2) : C i 0 = (1 : Matrix (Fin 2) (Fin 2) ℤ) i 1 := by
    rw [← hleft]
    simp [C, Matrix.mul_apply, A, B, colMat]
  have h00 : C 0 0 = 0 := by simpa using hcol 0
  have h10 : C 1 0 = 1 := by simpa using hcol 1
  have h01 : C 0 1 = 1 := by
    rw [Matrix.det_fin_two, h00, h10] at hdet
    simpa using hdet
  refine ⟨C 1 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h10, h01]
