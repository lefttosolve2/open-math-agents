import OMAStatements.S_mse_116064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_116064.main := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, m, hm⟩
    by_contra hne
    rcases (show n ≤ 2 ∨ 4 ≤ n by omega) with h | h
    · interval_cases n
      · have : m < 3 := by nlinarith
        interval_cases m <;> norm_num at hm
      · have : m < 6 := by nlinarith
        interval_cases m <;> norm_num at hm
    · have h1 : (2 * n ^ 2 + n) ^ 2 < (2 * m) ^ 2 := by nlinarith
      have h2 : (2 * m) ^ 2 < (2 * n ^ 2 + n + 1) ^ 2 := by nlinarith [Nat.mul_le_mul_right n h]
      have h1' : 2 * n ^ 2 + n < 2 * m := by
        by_contra hc
        push_neg at hc
        have := Nat.pow_le_pow_left hc 2
        omega
      have h2' : 2 * m < 2 * n ^ 2 + n + 1 := by
        by_contra hc
        push_neg at hc
        have := Nat.pow_le_pow_left hc 2
        omega
      omega
  · rintro rfl
    exact ⟨by norm_num, 11, by norm_num⟩
