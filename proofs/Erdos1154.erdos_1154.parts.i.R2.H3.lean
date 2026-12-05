import OMAReductions.R_Erdos1154_erdos_1154_parts_i_R2
-- Step Erdos1154.erdos_1154.parts.i.R2.H3: hypothesis H3 of reduction Erdos1154.erdos_1154.parts.i.R2
-- Credit: @ehsanmok
-- Hausdorff dimension is monotone under inclusion (dimH_mono).

theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_i_R2.H3 := by
  intro _ _ h
  exact dimH_mono h
