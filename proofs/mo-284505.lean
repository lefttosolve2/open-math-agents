import OMAStatements.S_mo_284505

/-!
# Proof for MathOverflow 284505

Proves `OMA.S_mo_284505.main`: verifies the Dirac measure at `0` on `[0, 1]` and `(0, 1)`
together with the corresponding Bochner integrals of their indicator functions.
-/

open MeasureTheory Set

/-- Proves `OMA.S_mo_284505.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measure.dirac_apply_of_mem (by norm_num : (0 : ℝ) ∈ Icc 0 1)]
  · rw [Measure.dirac_apply]
    simp
  · rw [integral_dirac]
    simp
  · rw [integral_dirac]
    simp
