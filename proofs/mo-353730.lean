import OMAStatements.S_mo_353730
import Mathlib

/-!
Proof of mo-353730. The product of the two Gaussian laws is a probability measure with the
given marginals (`Measure.map_fst_prod`, `Measure.map_snd_prod`). For a diagonal real matrix
`Xᴴ X` is the diagonal of squares, diagonalized by the identity. The swap matrix is unitary,
and the event `1 = 1` has probability one while `Swap = 1` is empty.
Credit: @yhay81
-/

open MeasureTheory ProbabilityTheory OMA.S_mo_353730

theorem OMA.solution : type_of% @OMA.S_mo_353730.main := by
  intro μ
  have hμ : IsProbabilityMeasure μ := by
    simp only [μ]; infer_instance
  refine ⟨hμ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [μ, Measure.map_fst_prod, measure_univ, one_smul]
  · simp only [μ, Measure.map_snd_prod, measure_univ, one_smul]
  · intro ω
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Eigenvalues, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two, pow_two,
        Complex.conj_ofReal]
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Swap, Matrix.mul_apply, Fin.sum_univ_two]
  · have hne : (Swap * (1 : Mat)) ≠ 1 := by
      intro h
      have := congrFun (congrFun h 0) 0
      simp [Swap] at this
    simp only [Set.setOf_true, hne, Set.setOf_false, measure_univ, measure_empty]
    exact one_ne_zero
