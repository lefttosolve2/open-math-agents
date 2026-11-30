import OMAStatements.S_wp_hilbert_s_12th_problem
import Mathlib

theorem OMA.solution : type_of% @OMA.S_wp_hilbert_s_12th_problem.main := by
  intro L _ _ n _ _
  exact IsCyclotomicExtension.isAbelianGalois {n} ℚ L
