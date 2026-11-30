import OMAReductions.R_Erdos601_erdos_601_variants_universal_R2
-- Step Erdos601.erdos_601.variants.universal.R2.H3: hypothesis H3 of reduction Erdos601.erdos_601.variants.universal.R2
-- Credit: @ehsanmok
-- 1 < ω ≤ ω_1, so Ordinal.right_le_opow gives α ≤ (ω_1) ^ α.

open Cardinal Ordinal

theorem OMA.solution : OMA.R_Erdos601_erdos_601_variants_universal_R2.H3 := by
  intro α
  exact Ordinal.right_le_opow α (lt_of_lt_of_le Ordinal.one_lt_omega0 (Ordinal.omega0_le_omega 1))
