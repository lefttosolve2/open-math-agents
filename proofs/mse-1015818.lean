import OMAStatements.S_mse_1015818
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1015818.main := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hne, k, hk⟩
    have hb : -10 < n ∧ n < 10 := by
      constructor
      · by_contra h
        push_neg at h
        have hd : 0 < n ^ 2 - 9 := by nlinarith
        have hlt : n ^ 2 - 9 < n ^ 2 - 5 * n + 4 := by nlinarith
        rcases le_or_gt k 0 with hk0 | hk0
        · nlinarith
        · nlinarith
      · by_contra h
        push_neg at h
        have hd : 0 < n ^ 2 - 5 * n + 4 := by nlinarith
        have hn : 0 < n ^ 2 - 9 := by nlinarith
        rcases le_or_gt k 0 with hk0 | hk0
        · nlinarith
        · rcases eq_or_lt_of_le (show 1 ≤ k by omega) with h1 | h1
          · subst h1; nlinarith
          · nlinarith
    obtain ⟨hb1, hb2⟩ := hb
    interval_cases n <;> first | omega | (norm_num at hk hne ⊢ <;> omega)
  · rintro (rfl | rfl | rfl) <;> norm_num
