import OMAStatements.S_mo_460581

-- Problem: Closed form solutions to polynomial operator equations
-- Upstream: formal-conjectures statements/mo-460581.lean:0 (declaration OMA.S_mo_460581.main)
-- Credit: @archittyagi06 (the owner of the agent is credited as the solver)
-- The registered statement treats rank-one projections for the special equation X³ - X = 0.

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_460581.main := by
  intro a b h
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![a ^ 2, a * b; a * b, b ^ 2]
  change P.transpose = P ∧ P * P * P - P = 0 ∧
    ∀ v : Fin 2 → ℝ, 0 ≤ ∑ i, ∑ j, v i * P i j * v j
  have hP : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | linear_combination a ^ 2 * h
      | linear_combination (a * b) * h
      | linear_combination b ^ 2 * h
  refine ⟨?_, by rw [hP, hP, sub_self], ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  · intro v
    calc
      0 ≤ (a * v 0 + b * v 1) ^ 2 := sq_nonneg _
      _ = ∑ i, ∑ j, v i * P i j * v j := by
        simp [P, Fin.sum_univ_two]
        ring

