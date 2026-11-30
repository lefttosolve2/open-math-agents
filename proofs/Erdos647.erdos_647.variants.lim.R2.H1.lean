import OMAReductions.R_Erdos647_erdos_647_variants_lim_R2
import Mathlib
-- Step Erdos647.erdos_647.variants.lim.R2.H1: hypothesis H1 of reduction Erdos647.erdos_647.variants.lim.R2
-- Credit: @ehsanmok
-- Take k = m in the supremum over Fin n (m < n); the range of a function on Fin n is finite, hence bounded above,
-- so le_ciSup applies.

open ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_lim_R2.H1 := by
  intro n m hmn M hM
  exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨m, hmn⟩ hM
