import OMAStatements.S_mo_353730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_353730.main := by
  intro μ
  have hswap : (OMA.S_mo_353730.Swap * (1 : OMA.S_mo_353730.Mat)) ≠ 1 := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [OMA.S_mo_353730.Swap, Matrix.mul_apply, Fin.sum_univ_two] at this
  have hp : MeasureTheory.IsProbabilityMeasure μ := by
    show MeasureTheory.IsProbabilityMeasure ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 4))
    infer_instance
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 4)).map Prod.fst = _
    rw [MeasureTheory.Measure.map_fst_prod]; simp
  · show ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 4)).map Prod.snd = _
    rw [MeasureTheory.Measure.map_snd_prod]; simp
  · intro ω
    ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_353730.X, OMA.S_mo_353730.Eigenvalues, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, pow_two]
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_353730.Swap, Matrix.mul_apply, Fin.sum_univ_two]
  · have h1 : {ω : ℝ × ℝ | (1 : OMA.S_mo_353730.Mat) = 1} = Set.univ := by ext; simp
    have h2 : {ω : ℝ × ℝ | OMA.S_mo_353730.Swap * (1 : OMA.S_mo_353730.Mat) = 1} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hswap
    rw [h1, h2]
    simp [hp.measure_univ]
