import OMAStatements.S_mo_263428
import Mathlib

/-!
The sequence is by definition Mathlib's Stirling.stirlingSeq, whose limit √π is
Stirling.tendsto_stirlingSeq_sqrt_pi.
-/

theorem OMA.solution : type_of% @OMA.S_mo_263428.main := by
  exact Stirling.tendsto_stirlingSeq_sqrt_pi
