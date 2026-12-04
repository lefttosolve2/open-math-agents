import OMAStatements.S_mo_450065
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450065.main := by
  intro X
  have hX0 : X 0 = 1 / 2 := by
    simp only [X]
    norm_num
  refine ⟨hX0, by simp only [X]; norm_num, ?_⟩
  intro t ht
  have h0 : max (t - 1) 0 = 0 := max_eq_right (by linarith [ht.2])
  rw [h0, hX0]
  refine ⟨rfl, ?_⟩
  have h : HasDerivAt X (-(9 / 4 * 1)) t :=
    ((hasDerivAt_id t).const_mul (9 / 4 : ℝ)).const_sub (1 / 2 : ℝ)
  exact h.congr_deriv (by norm_num)
