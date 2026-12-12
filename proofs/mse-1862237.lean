import OMAStatements.S_mse_1862237
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1862237.main := by
  have key : ∀ x : ℕ, 5 < Real.logb 2 ((4 : ℝ) ^ x - 2 * 2 ^ x + 17) ↔ 5 < (2 : ℝ) ^ x := by
    intro x
    have e : (4 : ℝ) ^ x = ((2 : ℝ) ^ x) ^ 2 := by rw [sq, ← mul_pow]; norm_num
    have h32 : (2 : ℝ) ^ (5 : ℝ) = 32 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have htp : (0 : ℝ) < 2 ^ x := by positivity
    rw [e, Real.lt_logb_iff_rpow_lt (by norm_num) (by nlinarith [sq_nonneg ((2 : ℝ) ^ x - 1)]), h32]
    constructor <;> intro h <;> nlinarith
  have hS : {x : ℕ | 0 < x ∧ ¬ 5 < Real.logb 2 ((4 : ℝ) ^ x - 2 * 2 ^ x + 17)} = ({1, 2} : Set ℕ) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, key]
    constructor
    · rintro ⟨hx, h⟩
      push_neg at h
      have : x < 3 := by
        by_contra hc
        push_neg at hc
        have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hc
        norm_num at this
        linarith
      omega
    · rintro (rfl | rfl) <;> norm_num
  rw [hS]
  exact Set.ncard_pair (by norm_num)
