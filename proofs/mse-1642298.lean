import OMAStatements.S_mse_1642298
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1642298.main := by
  intro F
  have aux : ∀ x : ℝ, x ≠ 0 → x ≠ 1 → (x - 1) / x ≠ 0 ∧ (x - 1) / x ≠ 1 ∧ -1 / (x - 1) ≠ 0 ∧ -1 / (x - 1) ≠ 1 ∧ ((x - 1) / x - 1) / ((x - 1) / x) = -1 / (x - 1) ∧ (-1 / (x - 1) - 1) / (-1 / (x - 1)) = x := by
    intro x hx0 hx1
    have hx1' : x - 1 ≠ 0 := sub_ne_zero.2 hx1
    refine ⟨div_ne_zero hx1' hx0, ?_, div_ne_zero (by norm_num) hx1', ?_, ?_, ?_⟩
    · intro h; rw [div_eq_one_iff_eq hx0] at h; linarith
    · intro h; rw [div_eq_one_iff_eq hx1'] at h; exact hx0 (by linarith)
    · first | (field_simp; ring) | field_simp
    · first | (field_simp; ring) | field_simp
  constructor
  · intro h x hx0 hx1
    obtain ⟨y0, y1, z0, z1, ey, ez⟩ := aux x hx0 hx1
    have h1 := h x hx0 hx1
    have h2 := h _ y0 y1
    have h3 := h _ z0 z1
    rw [ey] at h2
    rw [ez] at h3
    have hF : F x = ((1 + x) - (1 + (x - 1) / x) + (1 + -1 / (x - 1))) / 2 := by linarith
    rw [hF]
    have hx1' : x - 1 ≠ 0 := sub_ne_zero.2 hx1
    first | (field_simp; ring) | field_simp
  · intro hF x hx0 hx1
    obtain ⟨y0, y1, -, -, -, -⟩ := aux x hx0 hx1
    rw [hF x hx0 hx1, hF _ y0 y1]
    have hx1' : x - 1 ≠ 0 := sub_ne_zero.2 hx1
    have ey1 : (x - 1) / x - 1 = -1 / x := by rw [div_sub_one hx0]; ring
    rw [ey1]
    first | (field_simp; ring) | field_simp
