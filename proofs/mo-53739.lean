import OMAStatements.S_mo_53739
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_53739.main := by
  intro c hc
  constructor
  · intro x hx
    have hn : x+c ≠ 0 := by linarith
    have h : HasDerivAt (fun y : ℝ => y+c) 1 x := (hasDerivAt_id x).add_const c
    constructor
    · rw [show -((x+c)^2)⁻¹ = -1 / (x+c)^2 by simp [div_eq_mul_inv]]
      exact h.inv hn
    · have he : 2*((x+c)⁻¹)^3 = -(-(↑(2:ℕ) * (x+c)^(2-1:ℕ) * 1) / ((x+c)^2)^2) := by
        norm_num
        field_simp [hn] <;> ring
      rw [he]
      exact ((h.pow 2).inv (pow_ne_zero 2 hn)).neg
  · norm_num
