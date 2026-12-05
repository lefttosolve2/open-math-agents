import OMAStatements.S_mo_371274
open OMA.S_mo_371274
open Matrix
namespace OMAAux_S_mo_371274

theorem main_aux : ∀ (m n : ℕ) (X W : Matrix (Fin m) (Fin n) ℝ)
  (B : Matrix (Fin n) (Fin n) ℝ),
  B * ((X+W).transpose * (X+W)) = 1 →
  ((X+W) * B * (X+W).transpose) * X =
    X + W - ((X+W) * B * (X+W).transpose) * W  := by
  intro m n X W B hB
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin m) (Fin n) ℝ, Y = X + W := ⟨_, rfl⟩
  rw [← hY] at hB ⊢
  have h1 : (Y * B * Y.transpose) * Y = Y := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hB, Matrix.mul_one]
  have hX : X = Y - W := by rw [hY, add_sub_cancel_right]
  rw [hX, Matrix.mul_sub, h1]
end OMAAux_S_mo_371274

theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by exact @OMAAux_S_mo_371274.main_aux
