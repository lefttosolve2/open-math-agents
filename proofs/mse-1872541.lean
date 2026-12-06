import OMAStatements.S_mse_1872541
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1872541.main := by
  intro A B hA hB
  have hs : 0 < A + B := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (2 * A + B) / (A + B) := ⟨_, rfl⟩
  have hxe : x * (A + B) = 2 * A + B := by
    rw [hx]
    exact div_mul_cancel₀ _ hs.ne'
  have hx1 : 1 < x := by
    rw [hx, lt_div_iff₀ hs]
    linarith
  have hx2 : x < 2 := by
    rw [hx, div_lt_iff₀ hs]
    linarith
  refine ⟨x, ⟨hx1, hx2⟩, ?_⟩
  rw [div_add_div _ _ (sub_pos.mpr hx1).ne' (sub_neg.mpr hx2).ne, div_eq_zero_iff]
  left
  linear_combination hxe
