import OMAStatements.S_mse_3136672
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3136672.main := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 + 4)) (0, 0) := by
    apply ContinuousAt.div continuous_fst.continuousAt
    · exact ((continuous_snd.add continuous_const).sqrt).continuousAt
    · norm_num
  have h := hc.tendsto
  simpa using h
