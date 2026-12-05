import OMAStatements.S_arxiv_2504_09901
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09901.main := by
  let a : Fin 6 → ℝ := ![Real.pi / 5, Real.pi / 10, Real.pi / 10, Real.pi / 5, Real.pi / 10, Real.pi / 10]
  let b : Fin 6 → ℝ := ![3 * Real.pi / 5, Real.pi / 10, Real.pi / 10, Real.pi / 5, Real.pi / 10, Real.pi / 10]
  let c : Fin 6 → ℝ := ![Real.pi / 5, 4 * Real.pi / 5, 4 * Real.pi / 5, 3 * Real.pi / 5, 4 * Real.pi / 5, 4 * Real.pi / 5]
  refine Exists.intro a ?_
  refine Exists.intro b ?_
  refine Exists.intro c ?_
  constructor
  · intro i
    fin_cases i <;> norm_num [a, b, c, Real.pi_pos]
    ring_nf at *
    all_goals ring
  · norm_num [a, b, c]
    dsimp [a, b, c] at *; field_simp
    grind
