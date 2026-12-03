import OMAStatements.S_mo_371274

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B hB
  have hsum : ((X + W) * B * (X + W).transpose) * (X + W) = X + W := by
    calc
      ((X + W) * B * (X + W).transpose) * (X + W)
          = (X + W) * (B * ((X + W).transpose * (X + W))) := by simp only [Matrix.mul_assoc]
      _ = (X + W) * (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [hB]
      _ = X + W := Matrix.mul_one _
  rw [Matrix.mul_add] at hsum
  exact eq_sub_of_add_eq hsum
