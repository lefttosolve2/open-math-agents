import OMAStatements.S_mse_12434
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_12434.main := by
  intro x y hx hy hb h
  obtain ⟨M, hM⟩ := hb
  have h2 := h.const_mul M
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 ?_ ?_
  · intro n
    exact (hx n).le
  · intro n
    calc x n = (x n / y n) * y n := (div_mul_cancel₀ _ (hy n).ne').symm
      _ ≤ (x n / y n) * M := mul_le_mul_of_nonneg_left (hM n) (div_pos (hx n) (hy n)).le
      _ = M * (x n / y n) := mul_comm _ _
