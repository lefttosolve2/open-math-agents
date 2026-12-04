import OMAStatements.S_mo_371274

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B hB
  have key : ((X + W) * B * (X + W).transpose) * (X + W) = X + W := by
    have e : ((X + W) * B * (X + W).transpose) * (X + W)
        = (X + W) * (B * ((X + W).transpose * (X + W))) := by
      simp only [Matrix.mul_assoc]
    rw [e, hB, Matrix.mul_one]
  rw [Matrix.mul_add] at key
  rw [eq_sub_iff_add_eq, key]
