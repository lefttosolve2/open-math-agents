import OMAStatements.S_mo_247468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs h0 h1
  refine ⟨?_, fun w hw => ?_⟩
  · rw [div_mul_cancel₀ _ hs.ne', show (1 - μ - 1) = -μ by ring, abs_neg, abs_of_nonneg h0]
  · have h2 := (abs_le.mp hw).1
    have h3 : (1 - μ) / s ≤ w := by
      rw [div_le_iff₀ hs]
      linarith
    have h4 : 0 ≤ (1 - μ) / s := div_nonneg (by linarith) hs.le
    rw [abs_of_nonneg h4, abs_of_nonneg (le_trans h4 h3)]
    exact h3
