import OMAStatements.S_mo_247468
import Mathlib

/-!
First part: ((1-μ)/s)*s - 1 = -μ. Second part: |w s - 1| ≤ μ gives w s ≥ 1 - μ, so
w ≥ (1-μ)/s ≥ 0, and |(1-μ)/s| = (1-μ)/s ≤ w ≤ |w|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs h0 h1
  have e : (1 - μ) / s * s - 1 = -μ := by
    rw [div_mul_cancel₀ _ hs.ne']
    ring
  refine ⟨by rw [e, abs_neg]; exact (abs_of_nonneg h0).le, fun w hw => ?_⟩
  rw [abs_le] at hw
  have h2 : (1 - μ) / s ≤ w := by
    rw [div_le_iff₀ hs]
    linarith [hw.1]
  have h3 : 0 ≤ (1 - μ) / s := div_nonneg (by linarith) hs.le
  rw [abs_of_nonneg h3]
  exact h2.trans (le_abs_self w)
