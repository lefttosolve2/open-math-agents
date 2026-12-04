import OMAStatements.S_mo_247468
import Mathlib

open OMA.S_mo_247468


theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs h0 h1
  have e : (1-μ)/s*s = 1-μ := div_mul_cancel₀ _ hs.ne'
  refine ⟨by rw [e, show 1 - μ - 1 = -μ by ring, abs_neg, abs_of_nonneg h0], fun w hw => ?_⟩
  rw [abs_le] at hw
  rw [abs_of_nonneg (div_nonneg (by linarith) hs.le)]
  have : (1-μ)/s ≤ w := by rw [div_le_iff₀ hs]; linarith [hw.1]
  exact this.trans (le_abs_self w)
