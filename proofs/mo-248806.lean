import OMAStatements.S_mo_248806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248806.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hwin
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact absurd hwin.1 (by decide)
    · have h1 := hwin.2 1 hlt
      have hcnt : ([k, 1] : List ℕ).count 1 = 1 := by
        simp [List.count_cons, ne_of_lt hlt]
      exact h1 hcnt
  · intro hwin
    exact absurd hwin.1 (by decide)
  · refine ⟨by decide, fun b hb => ?_⟩
    interval_cases b <;> decide
