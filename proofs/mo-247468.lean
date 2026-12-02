import OMAStatements.S_mo_247468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs h0 h1
  have e : (1 - μ) / s * s = 1 - μ := div_mul_cancel₀ _ (ne_of_gt hs)
  refine ⟨?_, ?_⟩
  · rw [e]
    rw [show (1 - μ - 1 : ℝ) = -μ by ring, abs_neg, abs_of_nonneg h0]
  · intro w hw
    have hq : 0 ≤ (1 - μ) / s := div_nonneg (by linarith) hs.le
    rw [abs_of_nonneg hq]
    have hw2 := (abs_le.mp hw).1
    have : 1 - μ ≤ w * s := by linarith
    have : (1 - μ) / s ≤ w := (div_le_iff₀ hs).mpr this
    exact le_trans this (le_abs_self w)
