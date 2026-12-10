import OMAStatements.S_mo_353730
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_mo_353730

theorem OMA.solution : type_of% @OMA.S_mo_353730.main := by
  intro μ
  have hS : Swap ≠ 1 := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [Swap] at this
  refine ⟨by infer_instance, ?_, ?_, ?_, by simp, ?_, ?_⟩
  · show ((gaussianReal 0 1).prod (gaussianReal 0 4)).map Prod.fst = gaussianReal 0 1
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  · show ((gaussianReal 0 1).prod (gaussianReal 0 4)).map Prod.snd = gaussianReal 0 4
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  · intro ω
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Eigenvalues, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, sq]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Swap, Matrix.mul_apply, Fin.sum_univ_two]
  · have h1 : {ω : ℝ × ℝ | (1 : Mat) = 1} = Set.univ := by ext; simp
    have h2 : {ω : ℝ × ℝ | Swap * (1 : Mat) = 1} = ∅ := by
      ext; simp [hS]
    rw [h1, h2, measure_empty]
    haveI : IsProbabilityMeasure μ := by
      show IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 4)); infer_instance
    rw [measure_univ]
    exact one_ne_zero
