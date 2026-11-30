import OMAStatements.S_mo_264797
import Mathlib

/-!
# mo-264797: bounds for a solution value of `F x = exp (-η (1 - ∫ F (x - y) g y))`

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/264797 (MathOverflow question 264797)

Proof. Write `I` for the convolution integral, so `0 ≤ I ≤ 1`. Since `η ≥ 0`,
`-η ≤ -η * (1 - I) ≤ 0`. Monotonicity of `Real.exp` then gives
`exp (-η) ≤ exp (-η * (1 - I)) = F x ≤ exp 0 = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_264797.main := by
  intro η x F g hη hlo hhi heq
  rw [heq]
  constructor
  · apply Real.exp_le_exp.mpr
    nlinarith
  · apply Real.exp_le_one_iff.mpr
    nlinarith
