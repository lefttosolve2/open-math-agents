import OMAStatements.S_mo_3699
import Mathlib

/-!
Multiplying by cos θ > 0, the first claim becomes cos (φ - θ) ≤ 1. The second is
cos φ ^ 2 + sin φ ^ 2 = 1 after multiplying by cos φ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_3699.main := by
  intro θ φ hθ
  constructor
  · rw [le_div_iff₀ hθ]
    have h : (Real.cos φ + Real.sin φ * (Real.sin θ / Real.cos θ)) * Real.cos θ
        = Real.cos (φ - θ) := by
      rw [Real.cos_sub]
      linear_combination Real.sin φ * Real.sin θ * inv_mul_cancel₀ hθ.ne'
    rw [h]
    exact Real.cos_le_one _
  · intro hφ
    rw [eq_div_iff hφ.ne']
    linear_combination Real.sin φ ^ 2 * inv_mul_cancel₀ hφ.ne' + Real.sin_sq_add_cos_sq φ
