import OMAStatements.S_mo_263428
import Mathlib

/-!
# Stirling's asymptotic formula for `n!` (MathOverflow 263428)

Applies Mathlib's `Stirling.tendsto_stirlingSeq_sqrt_pi` directly.
-/

theorem OMA.solution : type_of% @OMA.S_mo_263428.main := by
  refine Stirling.tendsto_stirlingSeq_sqrt_pi.congr fun n => ?_
  simp [Stirling.stirlingSeq]
