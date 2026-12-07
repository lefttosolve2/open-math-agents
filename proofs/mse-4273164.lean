import OMAStatements.S_mse_4273164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4273164.main := by
  intro x
  refine IsLUB.csSup_eq ⟨?_, ?_⟩ ?_
  · rintro y ⟨q, hq, rfl⟩
    exact hq.le
  · intro b hb
    by_contra hlt
    push_neg at hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have := hb ⟨q, hq2, rfl⟩
    linarith
  · obtain ⟨q, -, hq2⟩ := exists_rat_btwn (sub_one_lt x)
    exact ⟨q, q, hq2, rfl⟩
