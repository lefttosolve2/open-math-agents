import OMAReductions.R_erdos_870_R1
import Mathlib

-- READY step erdos-870.R1.H1 | PR 116628 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_erdos_870_R1.H1 := by
  intro h k hk
  obtain ⟨m, hm⟩ := h k hk
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨1 / ((m : ℝ) + 1), by positivity, fun A hA hev => hm A hA ?_⟩
  filter_upwards [hev] with n hn
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hn hpos.le)
  field_simp
