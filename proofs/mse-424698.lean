import OMAStatements.S_mse_424698
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_424698.main := by
  apply LipschitzOnWith.uniformContinuousOn (K := 1)
  apply LipschitzOnWith.of_le_add
  intro x hx y hy
  simp only [Set.mem_Ici] at hx hy
  rw [Real.dist_eq]
  rcases le_total x y with h | h
  · have h1 := Real.log_le_log (by linarith) h
    have h2 := abs_nonneg (x - y)
    linarith
  · have hy0 : 0 < y := by linarith
    have hx0 : 0 < x := by linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [Real.log_div hx0.ne' hy0.ne'] at h1
    have h2 : x / y - 1 ≤ x - y := by
      rw [div_sub_one hy0.ne', div_le_iff₀ hy0]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]
    have h3 : x - y ≤ |x - y| := le_abs_self _
    linarith
