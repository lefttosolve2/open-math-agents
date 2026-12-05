import OMAStatements.S_mo_272185

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by
  intro n U Y hU
  calc
    _ = trace (Uᴴ * (Yᴴ * (U * Uᴴ) * Y * U)) := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = trace (Uᴴ * (Yᴴ * Y * U)) := by rw [hU, mul_one]
    _ = trace ((Yᴴ * Y) * (U * Uᴴ)) := by
      rw [trace_mul_comm, Matrix.mul_assoc]
    _ = trace (Yᴴ * Y) := by rw [hU, mul_one]
