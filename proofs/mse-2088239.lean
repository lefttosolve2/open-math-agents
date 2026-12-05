import OMAStatements.S_mse_2088239
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2088239.main := by
  have key : ∀ a b : ℝ, (∃ x : ℝ, x ^ 2 + 2 * (1 + a) * x + (3 * a ^ 2 + 4 * a * b + 4 * b ^ 2 + 2) = 0) → a = 1 ∧ b = -1 / 2 := by
    rintro a b ⟨x, hx⟩
    have h1 : (a - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x + 1 + a), sq_nonneg (a + 2 * b), sq_nonneg (a - 1)]
    have h2 : (a + 2 * b) ^ 2 = 0 := by nlinarith [sq_nonneg (x + 1 + a), sq_nonneg (a + 2 * b), sq_nonneg (a - 1)]
    have h1' := (pow_eq_zero_iff two_ne_zero).mp h1
    have h2' := (pow_eq_zero_iff two_ne_zero).mp h2
    constructor <;> linarith
  refine ⟨⟨(1, -1 / 2), ⟨-2, by norm_num⟩, ?_⟩, fun a b h => ?_⟩
  · rintro ⟨a, b⟩ h
    obtain ⟨rfl, rfl⟩ := key a b h
    rfl
  · obtain ⟨rfl, rfl⟩ := key a b h
    norm_num
