import OMAStatements.S_mse_767189
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_767189.main := by
  intro a b c d h1 h2
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by ring⟩
  obtain ⟨z, rfl⟩ : ∃ z, c = z + 1 := ⟨c - 1, by ring⟩
  obtain ⟨w, rfl⟩ : ∃ w, d = w + 1 := ⟨d - 1, by ring⟩
  have hs : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 4 := by nlinarith
  have e : 4 * ((x + 1) ^ 3 + (y + 1) ^ 3 + (z + 1) ^ 3 + (w + 1) ^ 3) - ((x + 1) ^ 4 + (y + 1) ^ 4 + (z + 1) ^ 4 + (w + 1) ^ 4) = 52 - (x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4) := by
    nlinarith
  rw [e]
  have hsq : (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) ^ 2 = 16 := by rw [hs]; norm_num
  constructor
  · nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg y), mul_nonneg (sq_nonneg x) (sq_nonneg z), mul_nonneg (sq_nonneg x) (sq_nonneg w), mul_nonneg (sq_nonneg y) (sq_nonneg z), mul_nonneg (sq_nonneg y) (sq_nonneg w), mul_nonneg (sq_nonneg z) (sq_nonneg w)]
  · nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1), sq_nonneg (z ^ 2 - 1), sq_nonneg (w ^ 2 - 1)]
