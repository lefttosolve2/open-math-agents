import OMAStatements.S_mse_58460
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_58460.main := by
  rintro ⟨A, hA⟩
  obtain ⟨B, hB⟩ : ∃ B, B = A ^ 1002 := ⟨_, rfl⟩
  have h2 : B * B = !![-1, 0; 0, -2] := by
    rw [hB, ← pow_add]
    exact hA
  have hcomm : B * !![-1, 0; 0, -2] = !![-1, 0; 0, -2] * B := by
    rw [← h2]
    exact (mul_assoc B B B).symm
  have e01 := congrFun (congrFun hcomm 0) 1
  have e00 := congrFun (congrFun h2 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e01 e00
  have h01 : B 0 1 = 0 := by linarith
  simp [h01] at e00 <;> nlinarith [sq_nonneg (B 0 0), mul_self_nonneg (B 0 0)]
