import OMAStatements.S_mo_209236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209236.main := by
  refine ⟨fun u v => ?_, 2 * Real.pi / 3, 2 * Real.pi / 3, ?_⟩
  · have h : Real.cos v
        = Real.cos (u+v) * Real.cos u + Real.sin (u+v) * Real.sin u := by
      rw [← Real.cos_sub]
      congr 1
      ring
    nlinarith [sq_nonneg (1 + Real.cos u + Real.cos (u+v)),
      sq_nonneg (Real.sin u + Real.sin (u+v)),
      Real.sin_sq_add_cos_sq u, Real.sin_sq_add_cos_sq (u+v)]
  · have h1 : Real.cos (2 * Real.pi / 3) = -1/2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    have h2 : Real.cos (2 * Real.pi / 3 + 2 * Real.pi / 3) = -1/2 := by
      rw [show 2 * Real.pi / 3 + 2 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
      ring
    rw [h2, h1]
    norm_num
