import OMAStatements.S_mo_209236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209236.main := by
  refine ⟨?_, ?_⟩
  · intro u v
    rw [Real.cos_add]
    nlinarith [sq_nonneg (1 + Real.cos u + Real.cos v), sq_nonneg (Real.sin u - Real.sin v),
      Real.sin_sq_add_cos_sq u, Real.sin_sq_add_cos_sq v]
  · refine ⟨2 * Real.pi / 3, 2 * Real.pi / 3, ?_⟩
    have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    have h2 : 2 * Real.pi / 3 + 2 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [h2, Real.cos_add_pi, h1, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
