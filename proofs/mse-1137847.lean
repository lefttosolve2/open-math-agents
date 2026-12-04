import OMAStatements.S_mse_1137847
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1137847.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro x ⟨n, k, hnk, rfl⟩
    rw [div_le_one (by positivity)]
    calc (2 : ℝ) ^ n ≤ 3 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      _ ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hnk
  · intro b hb
    exact hb ⟨0, 0, le_rfl, by norm_num⟩
  · rintro x ⟨n, k, hnk, rfl⟩
    positivity
  · intro b hb
    by_contra hlt
    push_neg at hlt
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hlt (by norm_num : (2 / 3 : ℝ) < 1)
    have h1 := hb ⟨k, k, le_rfl, rfl⟩
    rw [← div_pow] at h1
    linarith
