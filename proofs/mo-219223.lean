import OMAStatements.S_mo_219223
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_219223.main := by
  intro ε hε
  refine ⟨fun x hx i j hij => lt_trans hε (hx i j hij), fun h => ?_⟩
  have hx : (![0, ε/2] : Fin 2 → ℝ) ∈ OMA.S_mo_219223.config 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show 0 < dist (0:ℝ) (ε/2)
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε)]
      exact half_pos hε
    · show 0 < dist (ε/2) (0:ℝ)
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_pos hε
    · exact absurd rfl hij
  have h1 : ε < dist (0:ℝ) (ε/2) := h hx 0 1 (by decide)
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε)] at h1
  linarith
