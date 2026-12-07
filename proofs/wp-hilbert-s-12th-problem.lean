import OMAStatements.S_wp_hilbert_s_12th_problem

-- Adapted from the Apache-2.0 open batch PR #187411 by xor2k.

open OMA.S_wp_hilbert_s_12th_problem

theorem OMA.solution : type_of% @OMA.S_wp_hilbert_s_12th_problem.main := by
  intro L _ _ n _ _
  exact IsCyclotomicExtension.isAbelianGalois {n} ℚ L
