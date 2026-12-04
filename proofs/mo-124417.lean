import OMAStatements.S_mo_124417
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨AddSubgroup.zmultiples (1 : ℚ), AddSubgroup.mem_zmultiples 1, ?_⟩
  intro h
  obtain ⟨k, hk⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hk
  have h2 : (2 : ℚ) * (k : ℚ) = 1 := by linarith
  have h2z : (2 : ℤ) * k = 1 := by exact_mod_cast h2
  omega
