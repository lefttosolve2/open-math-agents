import OMAStatements.S_mse_2568182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2568182.main := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e : ∀ p : ℝ × ℝ, g 0 * p.1 + g 1 * p.2 + g 2 * (p.1 * p.2) + g 3 * p.1 ^ 2 + g 4 * p.2 ^ 2 = 0 := by
    intro p
    have := congrFun hg p
    simpa [Fin.sum_univ_five] using this
  have h1 := e (1, 0)
  have h2 := e (-1, 0)
  have h3 := e (0, 1)
  have h4 := e (0, -1)
  have h5 := e (1, 1)
  norm_num at h1 h2 h3 h4 h5
  intro i
  fin_cases i <;> (try simp) <;> linarith
