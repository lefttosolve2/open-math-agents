import OMAStatements.S_mse_1783946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1783946.main := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, m, hm⟩
    have h1 : n < m := by
      by_contra hc
      push_neg at hc
      have := Nat.pow_le_pow_left hc 2
      omega
    obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
    have hlin : n + 43 = 2 * n * k + k ^ 2 := by nlinarith [hm]
    have hk : k ≤ 6 := by nlinarith
    interval_cases k <;> simp only [pow_two] at hlin <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨by norm_num, 7, by norm_num⟩
    · exact ⟨by norm_num, 15, by norm_num⟩
    · exact ⟨by norm_num, 43, by norm_num⟩
