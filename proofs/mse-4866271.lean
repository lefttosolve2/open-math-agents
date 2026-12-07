import OMAStatements.S_mse_4866271
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4866271.main := by
  intro k hk0 hk1
  have h1k : 0 < 1 - k := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 * k / (1 - k) := ⟨_, rfl⟩
  have hL0 : 0 < L := by
    rw [hL]
    exact div_pos (by linarith) h1k
  have hLk : L * (1 - k) = 2 * k := by rw [hL, div_mul_cancel₀ _ h1k.ne']
  refine ⟨L, hL0, fun t ht0 ht1 => ?_⟩
  have hden : 0 < 1 - k * t := by nlinarith
  have hLt : L * (1 - k) * t = 2 * k * t := by rw [hLk]
  have hint := mul_nonneg (mul_nonneg (mul_nonneg hL0.le ht0) hk0.le) (sub_nonneg.mpr ht1)
  calc (1 + k * t) / (1 - k * t) ≤ L * t + 1 := by
        rw [div_le_iff₀ hden]
        nlinarith
    _ ≤ Real.exp (L * t) := Real.add_one_le_exp (L * t)
