import OMAStatements.S_mo_345726
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.ComputeDegree

-- The golden ratio φ = (1 + √5)/2 is a root of X² - X - 1, φ⁻¹ = φ - 1, and 1 < φ < 2 < √5.

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_345726.main := by
  have hφ : IsIntegral ℤ Real.goldenRatio := by
    refine ⟨X ^ 2 - X - 1, by monicity!, ?_⟩
    simp [Real.goldenRatio_sq]
  have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    rw [Real.inv_goldenRatio, ← Real.one_sub_goldenRatio]; ring
  refine ⟨Real.goldenRatio, ⟨1 / 2, 1 / 2, ?_⟩, hφ, ?_, Real.one_lt_goldenRatio, ?_⟩
  · simp [Real.goldenRatio]; ring
  · rw [hinv]
    refine ⟨X ^ 2 + X - 1, by monicity!, ?_⟩
    have := Real.goldenRatio_sq
    simp
    linear_combination this
  · have h2 : (2 : ℝ) < Real.sqrt 5 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [Real.goldenRatio_lt_two]
