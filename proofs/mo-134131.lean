import OMAStatements.S_mo_134131
import Mathlib

/-! Take t = y / (1 + x), the slope of the line from -1 to z; then t² = (1 - x)/(1 + x). -/

theorem OMA.solution : type_of% @OMA.S_mo_134131.main := by
  intro x y h hx
  have h1 : (1 + x) ≠ 0 := by
    intro h0
    apply hx
    linarith
  have ht : (y / (1 + x)) ^ 2 = (1 - x) / (1 + x) := by
    rw [div_pow, div_eq_div_iff (pow_ne_zero 2 h1) h1]
    have hy : y ^ 2 = 1 - x ^ 2 := by linarith
    rw [hy]
    ring
  have hden : (1 : ℚ) + (y / (1 + x)) ^ 2 ≠ 0 := by positivity
  refine ⟨y / (1 + x), ?_, ?_⟩
  · rw [eq_div_iff hden, ht]
    first
      | (field_simp; ring)
      | field_simp
      | (field_simp; linarith)
  · rw [eq_div_iff hden, ht]
    first
      | (field_simp; ring)
      | field_simp
      | (field_simp; linarith)
