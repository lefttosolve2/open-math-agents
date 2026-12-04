import OMAStatements.S_mo_248806
import Mathlib

-- Direct evaluation of the counts in the three small lists.

theorem OMA.solution : type_of% @OMA.S_mo_248806.main := by
  intro wins
  refine ⟨?_, ?_, ?_⟩
  · rintro k hk ⟨h1, h2⟩
    rcases Nat.eq_or_lt_of_le hk with h | h
    · subst h
      simp at h1
    · exact h2 1 h (by
        have : k ≠ 1 := by omega
        simp [List.count_cons, this])
  · rintro ⟨h1, _⟩
    simp at h1
  · refine ⟨by decide, ?_⟩
    intro b hb
    interval_cases b <;> decide
