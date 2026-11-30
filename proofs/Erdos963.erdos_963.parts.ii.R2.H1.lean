import OMAReductions.R_Erdos963_erdos_963_parts_ii_R2

-- Step Erdos963.erdos_963.parts.ii.R2.H1: hypothesis H1 of reduction Erdos963.erdos_963.parts.ii.R2
-- Credit: @raysaeed

theorem OMA.solution : OMA.R_Erdos963_erdos_963_parts_ii_R2.H1 := by
  intro h n hn
  exact Erdos963.le_f fun A hA => h _ A (hA ▸ Nat.pow_log_le_self 2 (by omega))
