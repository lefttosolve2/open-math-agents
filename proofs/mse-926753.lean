import OMAStatements.S_mse_926753
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_926753.main := by
  intro a
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · obtain ⟨r, -, hr2⟩ := exists_rat_btwn (show a - 1 < a by linarith)
    refine ⟨(r : ℝ), ?_⟩
    show (∃ q : ℚ, (q : ℝ) = (r : ℝ)) ∧ (r : ℝ) < a
    exact ⟨⟨r, rfl⟩, hr2⟩
  · rintro x ⟨_, hx⟩
    exact hx.le
  · intro w hw
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hw
    refine ⟨(r : ℝ), ?_, hr1⟩
    show (∃ q : ℚ, (q : ℝ) = (r : ℝ)) ∧ (r : ℝ) < a
    exact ⟨⟨r, rfl⟩, hr2⟩
