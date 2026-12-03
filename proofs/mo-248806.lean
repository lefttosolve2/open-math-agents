import OMAStatements.S_mo_248806
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_248806.main := by
  intro wins
  refine ⟨?_, ?_, ?_⟩
  · rintro k hk ⟨h1, h2⟩
    rcases Nat.lt_or_ge 1 k with h | h
    · apply h2 1 h
      have hk1 : k ≠ 1 := by omega
      simp [List.count_cons, hk1]
    · have : k = 1 := by omega
      subst this
      simp at h1
  · rintro ⟨h1, _⟩
    simp at h1
  · refine ⟨by simp, ?_⟩
    intro b hb
    interval_cases b <;> simp
