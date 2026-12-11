import OMAStatements.S_mse_2339573
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2339573.main := by
  intro m hm
  constructor
  · intro x
    have h := add_pow_le (sq_nonneg (Real.sin x)) (sq_nonneg (Real.cos x)) m
    rw [Real.sin_sq_add_cos_sq, one_pow, ← pow_mul, ← pow_mul] at h
    rw [div_le_iff₀ (by positivity)]
    linarith
  · refine ⟨Real.pi / 4, ?_⟩
    have hs : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hc : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [pow_mul, pow_mul, hs, hc]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, one_div_pow]
    ring
