import OMAStatements.S_mo_386490
import Mathlib

open MeasureTheory OMA.S_mo_386490 in
theorem OMA.solution : type_of% @OMA.S_mo_386490.main := by
  intro p hp
  have hp0 : 0 < p := by linarith
  refine ⟨Measure.dirac 0, Measure.dirac (1 / 2), fun x => -min |x| 1, inferInstance,
    inferInstance, ?_, ?_, ?_, ?_⟩
  · intro x y
    have h1 : |(-min |x| 1) - (-min |y| 1)| ≤ |x - y| := by grind
    have h2 : |(-min |x| 1) - (-min |y| 1)| ≤ 1 := by grind
    rw [Real.dist_eq]
    rcases le_or_gt 1 |x - y| with h | h
    · exact h2.trans (Real.one_le_rpow h (by positivity))
    · exact h1.trans (Real.self_le_rpow_of_le_one (abs_nonneg _) h.le
        (by rw [div_le_one hp0]; linarith))
  · exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)
  · rw [integral_dirac, integral_dirac]
    have hW : WpPow p (Measure.dirac 0) (Measure.dirac (1 / 2)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ p) := by
      unfold WpPow
      refine (iInf_le _ (Measure.dirac ((0 : ℝ), (1 / 2 : ℝ)))).trans ?_
      refine (iInf_le _ ⟨?_, ?_⟩).trans ?_
      · simp
      · simp
      · simp
    refine lt_of_le_of_lt hW ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have : (1 / 2 : ℝ) ^ p < (1 / 2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hp
    rw [Real.rpow_one] at this
    norm_num at this ⊢
    linarith
