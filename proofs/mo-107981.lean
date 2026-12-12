import OMAStatements.S_mo_107981
import Mathlib

theorem OMA.mo107981_aux (p q s e y : ℝ) (hqs : q*s ≠ 0) (hy : 2*q*s*y = 1 - e)
    (he : e^2 = 1-4*p*q*s^2) : y = p*s + q*s*y^2 := by
  have h2 : 2*q*s ≠ 0 := by
    have : 2*q*s = 2*(q*s) := by ring
    rw [this]
    exact mul_ne_zero two_ne_zero hqs
  apply mul_left_cancel₀ h2
  linear_combination (1 - (2*q*s*y + 1 - e)/2) * hy - (1/2) * he

theorem OMA.solution : type_of% @OMA.S_mo_107981.main := by
  intro p q s hqs hd d lo hi
  have hd2 : d^2 = 1-4*p*q*s^2 := Real.sq_sqrt hd
  have hdn : 0 ≤ d := Real.sqrt_nonneg _
  have hq : q ≠ 0 := by
    intro h; rw [h] at hqs; simp at hqs
  have hs : s ≠ 0 := by
    intro h; rw [h] at hqs; simp at hqs
  have hqs' : q*s ≠ 0 := mul_ne_zero hq hs
  have hlo : 2*q*s*lo = 1 - d := by
    simp only [lo]
    field_simp
  have hhi : 2*q*s*hi = 1 - (-d) := by
    simp only [hi]
    field_simp
    ring
  refine ⟨OMA.mo107981_aux p q s d lo hqs' hlo hd2,
    OMA.mo107981_aux p q s (-d) hi hqs' hhi (by rw [neg_sq]; exact hd2), ?_⟩
  have h2 : 0 < 2*q*s := by nlinarith
  simp only [lo, hi]
  rw [div_le_div_iff_of_pos_right h2]
  linarith
