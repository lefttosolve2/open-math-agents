import OMAReductions.R_oeis_a063897_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a063897_R1.H1 := by
  intro n hle
  refine ⟨65704, fun j hj => ?_⟩
  have hj4 : j ≤ 4 := by omega
  interval_cases j <;> (unfold OMA.S_oeis_a063897.F; constructor <;> norm_num)
