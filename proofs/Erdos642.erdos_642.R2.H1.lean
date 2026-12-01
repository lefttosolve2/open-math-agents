import OMAReductions.R_Erdos642_erdos_642_R2
import Mathlib

-- READY step Erdos642.erdos_642.R2.H1 | PR 116283 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos642_erdos_642_R2.H1 := by
  unfold OMA.R_Erdos642_erdos_642_R2.H1
  rintro ⟨C, hC⟩
  refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.Eventually.of_forall fun n => ?_)
  simp only [Real.norm_natCast]
  exact_mod_cast hC n
