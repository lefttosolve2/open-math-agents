import OMAStatements.S_mo_248806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248806.main := by
  intro wins
  refine ⟨?_, ?_, ?_⟩
  · intro k hk h
    obtain ⟨h1, h2⟩ : [k, 1].count k = 1 ∧ ∀ b < k, [k, 1].count b ≠ 1 := h
    rcases Nat.eq_or_lt_of_le hk with rfl | hk1
    · simp at h1
    · have hk' : k ≠ 1 := by omega
      exact h2 1 hk1 (by simp [List.count_cons, hk'])
  · intro h
    obtain ⟨h1, _⟩ : [1, 1, 1].count 1 = 1 ∧ ∀ b < 1, [1, 1, 1].count b ≠ 1 := h
    simp at h1
  · show [2, 1, 1].count 2 = 1 ∧ ∀ b < 2, [2, 1, 1].count b ≠ 1
    refine ⟨by decide, ?_⟩
    intro b hb
    interval_cases b <;> decide
